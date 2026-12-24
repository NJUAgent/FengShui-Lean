(() => {
  const DATA = window.VERIFIED_FENGSHUI_DATA;
  if (!DATA) {
    document.body.innerHTML = '<p style="padding:32px">未能加载 verified_data.js，请先运行：lake env lean --run Main.lean -- export-web</p>';
    return;
  }

  const guaByKey = Object.fromEntries(DATA.guas.map(g => [g.key, g]));
  const guaByLuoShu = Object.fromEntries(DATA.guas.map(g => [g.luoShu, g]));
  const mountainById = Object.fromEntries(DATA.mountains.map(m => [m.id, m]));

  // Application State
  const state = {
    birthYear: 2000,
    gender: 'male',
    period: 9,
    facingDeg: 315, // Default: facing 乾(315°), sitting 巽(135°) => 九运 巽山乾向
    mountainId: 10, // 巽
    policy: 'shen', // 'shen' | 'alwaysForward'
    selectedPalace: 6,
    highlightDoorKey: null,
    luoShuGrid: DATA.luoShu.map(r => [...r]),
    luoShuSteps: []
  };

  // Helper: map build year -> period (1..9), 1864..2043
  function periodFromYear(year) {
    const y = Number(year);
    if (!Number.isFinite(y)) return 9;
    const offset = ((Math.floor((y - 1864) / 20)) % 9 + 9) % 9;
    return offset + 1;
  }

  function periodRangeText(p) {
    const start = 1864 + (p - 1) * 20;
    const end = start + 19;
    return `${start}–${end}`;
  }

  // Helper: map sitting degree (0..359) -> { mountain, deltaFromCenter }
  // 壬(0)=345°, 子(1)=0°, 癸(2)=15°, ..., 亥(23)=330°
  function mountainFromSittingDeg(sitDeg) {
    const d = ((sitDeg % 360) + 360) % 360;
    const shifted = (d + 22.5) % 360; // 337.5° -> 0°
    const id = Math.floor(shifted / 15) % 24;
    const m = mountainById[id];
    let diff = d - m.centerDeg;
    if (diff > 180) diff -= 360;
    if (diff < -180) diff += 360;
    return { mountain: m, delta: diff };
  }

  function getMingInfo(year, gender) {
    const mod9 = ((Math.floor(year) % 9) + 9) % 9;
    return DATA.mingTable[gender][mod9];
  }

  function getChartRecord(period, mountainId) {
    return DATA.charts[period - 1][mountainId];
  }

  function getActiveChart() {
    const rec = getChartRecord(state.period, state.mountainId);
    return { rec, chart: rec[state.policy] };
  }

  // ==================== TABS ====================
  const tabs = document.querySelectorAll('.tab');
  const panels = document.querySelectorAll('.tab-panel');
  function switchTab(tabName) {
    tabs.forEach(t => {
      const on = t.dataset.tab === tabName;
      t.classList.toggle('active', on);
      t.setAttribute('aria-selected', String(on));
    });
    panels.forEach(p => p.classList.toggle('active', p.id === `tab-${tabName}`));
  }

  tabs.forEach(t => t.addEventListener('click', () => switchTab(t.dataset.tab)));
  document.getElementById('jumpTheoremsBtn').addEventListener('click', () => switchTab('museum'));

  // ==================== COMPASS SVG ====================
  function polarToXY(cx, cy, r, compassDeg) {
    // compassDeg: 0=North(top), 90=East(right), 180=South(bottom), 270=West(left)
    const rad = (compassDeg - 90) * Math.PI / 180;
    return [cx + r * Math.cos(rad), cy + r * Math.sin(rad)];
  }

  function arcSectorPath(cx, cy, rIn, rOut, startDeg, endDeg) {
    const [x1, y1] = polarToXY(cx, cy, rOut, startDeg);
    const [x2, y2] = polarToXY(cx, cy, rOut, endDeg);
    const [x3, y3] = polarToXY(cx, cy, rIn, endDeg);
    const [x4, y4] = polarToXY(cx, cy, rIn, startDeg);
    return `M ${x1} ${y1} A ${rOut} ${rOut} 0 0 1 ${x2} ${y2} L ${x3} ${y3} A ${rIn} ${rIn} 0 0 0 ${x4} ${y4} Z`;
  }

  function renderCompass() {
    const svg = document.getElementById('compassSvg');
    const cx = 180, cy = 180;
    const sitM = mountainById[state.mountainId];
    const faceM = mountainById[sitM.oppositeId];

    let html = '';

    // Outer degree ticks ring
    html += `<circle cx="${cx}" cy="${cy}" r="168" fill="#fffdf8" stroke="rgba(28,25,23,0.16)" stroke-width="1"/>`;
    const cardinals = [
      { deg: 0, text: 'N 0°' },
      { deg: 90, text: 'E 90°' },
      { deg: 180, text: 'S 180°' },
      { deg: 270, text: 'W 270°' }
    ];
    cardinals.forEach(c => {
      const [tx, ty] = polarToXY(cx, cy, 159, c.deg);
      html += `<text x="${tx}" y="${ty}" text-anchor="middle" dominant-baseline="central" font-size="9.5" font-family="var(--mono)" fill="#655d52" font-weight="700">${c.text}</text>`;
    });

    // 24 Mountain Sectors (outer ring: r 105..148)
    DATA.mountains.forEach(m => {
      const startDeg = (m.centerDeg - 7.5 + 360) % 360;
      const endDeg = (m.centerDeg + 7.5) % 360;
      const isSit = m.id === sitM.id;
      const isFace = m.id === faceM.id;
      let fill = m.isEast ? 'rgba(30,107,88,0.07)' : 'rgba(40,82,122,0.07)';
      let textColor = '#1c1917';
      if (isSit) {
        fill = '#28527a';
        textColor = '#fff';
      } else if (isFace) {
        fill = '#b9382c';
        textColor = '#fff';
      }
      const path = arcSectorPath(cx, cy, 106, 148, startDeg, endDeg);
      const [lx, ly] = polarToXY(cx, cy, 128, m.centerDeg);
      html += `<path class="compass-sector" data-mid="${m.id}" d="${path}" fill="${fill}" stroke="rgba(28,25,23,0.16)" stroke-width="0.9">
        <title>点击设为坐山：${m.pairName}（${m.palaceName}宅·${m.dragon}元龙·中心${m.centerDeg}°）</title>
      </path>`;
      html += `<text pointer-events="none" x="${lx}" y="${ly}" text-anchor="middle" dominant-baseline="central" font-size="13" font-family="var(--serif)" font-weight="${isSit || isFace ? 700 : 600}" fill="${textColor}">${m.name}</text>`;
    });

    // 8 Palace inner ring (r 64..106)
    const palaceCenters = [
      { key: 'kan', deg: 0 },
      { key: 'gen', deg: 45 },
      { key: 'zhen', deg: 90 },
      { key: 'xun', deg: 135 },
      { key: 'li', deg: 180 },
      { key: 'kun', deg: 225 },
      { key: 'dui', deg: 270 },
      { key: 'qian', deg: 315 }
    ];
    palaceCenters.forEach(p => {
      const g = guaByKey[p.key];
      const startDeg = (p.deg - 22.5 + 360) % 360;
      const endDeg = (p.deg + 22.5) % 360;
      const fill = g.isEast ? 'rgba(30,107,88,0.12)' : 'rgba(40,82,122,0.12)';
      const path = arcSectorPath(cx, cy, 64, 106, startDeg, endDeg);
      const [lx, ly] = polarToXY(cx, cy, 85, p.deg);
      html += `<path d="${path}" fill="${fill}" stroke="rgba(28,25,23,0.18)" stroke-width="0.9"/>`;
      html += `<text pointer-events="none" x="${lx}" y="${ly}" text-anchor="middle" dominant-baseline="central" font-size="13" font-family="var(--serif)" font-weight="700" fill="${g.isEast ? '#1e6b58' : '#28527a'}">${g.name}</text>`;
    });

    // Center disc + needle (Red arrow -> facingDeg, Blue tail -> sittingDeg)
    html += `<circle cx="${cx}" cy="${cy}" r="64" fill="#fffdf8" stroke="rgba(28,25,23,0.22)" stroke-width="1.2"/>`;
    const sitDeg = (state.facingDeg + 180) % 360;
    const [fx, fy] = polarToXY(cx, cy, 56, state.facingDeg);
    const [sx, sy] = polarToXY(cx, cy, 56, sitDeg);
    const [flx, fly] = polarToXY(cx, cy, 44, (state.facingDeg - 14 + 360) % 360);
    const [frx, fry] = polarToXY(cx, cy, 44, (state.facingDeg + 14) % 360);

    html += `<line x1="${cx}" y1="${cy}" x2="${sx}" y2="${sy}" stroke="#28527a" stroke-width="3.5" stroke-linecap="round"/>`;
    html += `<line x1="${cx}" y1="${cy}" x2="${fx}" y2="${fy}" stroke="#b9382c" stroke-width="3.5" stroke-linecap="round"/>`;
    html += `<polygon points="${fx},${fy} ${flx},${fly} ${frx},${fry}" fill="#b9382c"/>`;
    html += `<circle cx="${cx}" cy="${cy}" r="18" fill="#fffdf8" stroke="rgba(28,25,23,0.22)" stroke-width="1"/>`;
    html += `<text x="${cx}" y="${cy - 4}" text-anchor="middle" dominant-baseline="central" font-size="11" font-family="var(--serif)" font-weight="700" fill="#1c1917">${sitM.name}山</text>`;
    html += `<text x="${cx}" y="${cy + 9}" text-anchor="middle" dominant-baseline="central" font-size="10" font-family="var(--serif)" fill="#b9382c">${faceM.name}向</text>`;

    svg.innerHTML = html;

    svg.querySelectorAll('.compass-sector').forEach(el => {
      el.addEventListener('click', () => {
        const mid = Number(el.dataset.mid);
        const m = mountainById[mid];
        const opp = mountainById[m.oppositeId];
        state.mountainId = mid;
        state.facingDeg = opp.centerDeg;
        state.highlightDoorKey = null;
        renderAllWorkbench();
      });
    });
  }

  // ==================== WORKBENCH RENDER ====================
  function renderPeriodPills() {
    const container = document.getElementById('periodPills');
    container.innerHTML = '';
    for (let p = 1; p <= 9; p++) {
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = `period-pill ${p === state.period ? 'active' : ''}`;
      btn.textContent = `${p}运`;
      btn.title = `${periodRangeText(p)}`;
      btn.addEventListener('click', () => {
        state.period = p;
        state.highlightDoorKey = null;
        const midYear = 1864 + (p - 1) * 20 + 1;
        document.getElementById('buildYear').value = Math.min(2043, midYear);
        renderAllWorkbench();
      });
      container.appendChild(btn);
    }
    const nowTag = state.period === 9 ? '（当前所处元运）' : '';
    document.getElementById('periodHint').textContent =
      `已选 ${state.period}运：${periodRangeText(state.period)} 年${nowTag} · 当令旺星为 ${state.period}`;
  }

  function renderMingBanner() {
    const ming = getMingInfo(state.birthYear, state.gender);
    const el = document.getElementById('mingBanner');
    el.className = `ming-banner ${ming.isEast ? 'east' : 'west'}`;
    const fiveNote = ming.num === 5
      ? `（中宫五寄${state.gender === 'male' ? '坤' : '艮'}）`
      : '';
    el.innerHTML = `
      <div>
        <strong>${ming.guaName}命 ${guaByKey[ming.guaKey].symbol}</strong>
        <span>· ${ming.isEast ? '东四命' : '西四命'}</span>
        <span style="font-size:12px;opacity:.85">${fiveNote}</span>
      </div>
      <span class="mono-tag">命数 ${ming.num}</span>
    `;
  }

  function renderAngleControls() {
    const sitDeg = (state.facingDeg + 180) % 360;
    const { mountain, delta } = mountainFromSittingDeg(sitDeg);
    state.mountainId = mountain.id;

    document.getElementById('facingDeg').value = state.facingDeg;
    document.getElementById('facingDegNum').value = state.facingDeg;
    document.getElementById('angleReadout').textContent =
      `向 ${state.facingDeg}°（${mountain.oppositeName}）`;
    document.getElementById('sittingDegStat').textContent =
      `坐 ${sitDeg}° → ${mountain.name}山（${mountain.dragon}元·${mountain.isYang ? '阳' : '阴'}）`;

    const alertEl = document.getElementById('jianxiangAlert');
    if (Math.abs(delta) > 4.5) {
      alertEl.classList.remove('hidden');
      alertEl.textContent =
        `临界兼向提示：坐山 ${sitDeg}° 偏离 ${mountain.name}山中心（${mountain.centerDeg}°）达 ${Math.abs(delta).toFixed(1)}°，已落入交界 ±3° 替卦区；本台当前展示标准正向（下卦）排盘。`;
    } else {
      alertEl.classList.add('hidden');
    }
  }

  function starClass(starNum, period) {
    const sheng = (period % 9) + 1;
    if (starNum === period) return 'star-wang';
    if (starNum === sheng) return 'star-sheng';
    if (starNum === 5) return 'star-five';
    return '';
  }

  function renderSummaryAndGrid() {
    const ming = getMingInfo(state.birthYear, state.gender);
    const m = mountainById[state.mountainId];
    const { rec, chart } = getActiveChart();
    const sitGua = guaByKey[m.palaceKey];
    const faceGua = guaByKey[m.oppositePalaceKey];
    const lifeMatch = m.isEast === ming.isEast;

    document.getElementById('chartEyebrow').textContent =
      `${state.period}运 (${periodRangeText(state.period)}) · 山星${chart.mCenter}${chart.mForward ? '顺' : '逆'}飞 / 向星${chart.wCenter}${chart.wForward ? '顺' : '逆'}飞`;
    document.getElementById('chartTitle').textContent =
      `${m.pairName}（${sitGua.name}宅 · ${m.isEast ? '东四宅' : '西四宅'}）`;

    const badges = [];
    badges.push(
      lifeMatch
        ? `<span class="badge badge-good">✓ 宅命相配（同为${m.isEast ? '东' : '西'}四）</span>`
        : `<span class="badge badge-bad">✕ 东西四冲突（${ming.isEast ? '东' : '西'}四命住${m.isEast ? '东' : '西'}四宅）</span>`
    );
    badges.push(
      m.frontDoorAuspicious
        ? `<span class="badge badge-good">正向八宅：${m.frontDoorStar}（吉）</span>`
        : `<span class="badge badge-bad">正向八宅：${m.frontDoorStar}（凶）</span>`
    );
    const patClass =
      chart.patternKey === 'wangShanWangXiang' ? 'badge-good' :
      chart.patternKey === 'shangShanXiaShui' ? 'badge-bad' : 'badge-info';
    badges.push(`<span class="badge ${patClass}">玄空：${chart.pattern}</span>`);
    chart.tags.forEach(t => {
      const isBadTag = t.includes('伏吟') || t.includes('反吟');
      badges.push(`<span class="badge ${isBadTag ? 'badge-warn' : 'badge-good'}">${t}</span>`);
    });
    document.getElementById('chartBadges').innerHTML = badges.join('');

    // Policy diff banner
    const diffBanner = document.getElementById('policyDiffBanner');
    if (rec.policyDiff) {
      diffBanner.classList.remove('hidden');
      diffBanner.innerHTML =
        `<b>流派分歧局（24 / 216 之一）：</b>在《沈氏玄空学》下为 <b>${rec.shen.pattern}</b>（${rec.shen.tags.join('、') || '无'}），在“五黄一律顺飞”派下翻转为 <b>${rec.alwaysForward.pattern}</b>（${rec.alwaysForward.tags.join('、') || '无'}）。可点击右上角开关实时切换对比。`;
    } else {
      diffBanner.classList.add('hidden');
    }

    // 3x3 Luo Shu Grid: [4, 9, 2, 3, 5, 7, 8, 1, 6]
    const order = [4, 9, 2, 3, 5, 7, 8, 1, 6];
    const gridEl = document.getElementById('ninePalaceGrid');
    gridEl.innerHTML = '';

    order.forEach(pNum => {
      const cellData = chart.palaces[pNum - 1];
      const isCenter = pNum === 5;
      const g = isCenter ? null : guaByLuoShu[pNum];
      const isSit = pNum === m.palaceStar;
      const isFace = pNum === m.oppositePalaceStar;
      const isRecDoor = g && state.highlightDoorKey === g.key;
      const bz = isCenter ? null : DATA.bazhaiMatrix[m.palaceKey][g.key];

      const cell = document.createElement('div');
      cell.className = [
        'palace-cell',
        isCenter ? 'is-center' : '',
        isSit ? 'is-sitting' : '',
        isFace ? 'is-facing' : '',
        isRecDoor ? 'is-rec-door' : '',
        state.selectedPalace === pNum ? 'selected' : ''
      ].join(' ');

      const markers = [];
      if (isSit) markers.push('<span class="marker-pill marker-sit">坐</span>');
      if (isFace) markers.push('<span class="marker-pill marker-face">向</span>');
      if (isRecDoor) markers.push('<span class="marker-pill marker-door">建议门</span>');

      cell.innerHTML = `
        <div class="palace-top">
          <span>${isCenter ? '中宫 (5)' : `${g.dir} · ${pNum}`}</span>
          <div class="palace-markers">${markers.join('')}</div>
        </div>
        <div class="stars-row">
          <span class="star-m ${starClass(cellData.m, state.period)}" title="山星（主丁）">${cellData.m}</span>
          <span class="star-w ${starClass(cellData.w, state.period)}" title="向星（主财）">${cellData.w}</span>
        </div>
        <div class="star-y-wrap">
          <span class="star-y" title="运星（大运）">运 ${cellData.y}</span>
        </div>
        <div class="palace-bottom">
          ${isCenter
            ? '<span style="color:var(--ink-muted)">立极中宫</span><span></span>'
            : `<span class="bz-tag ${bz.auspicious ? 'bz-good' : 'bz-bad'}">八宅：${bz.name}${bz.auspicious ? '·吉' : '·凶'}</span>
               <span style="font-family:var(--mono);font-size:11px;color:var(--ink-muted)">${g.symbol}</span>`
          }
        </div>
      `;

      cell.addEventListener('click', () => {
        state.selectedPalace = pNum;
        renderSummaryAndGrid();
      });
      gridEl.appendChild(cell);
    });

    // Inspector text for selected palace
    const pNum = state.selectedPalace;
    const sel = chart.palaces[pNum - 1];
    const insp = document.getElementById('palaceInspector');
    if (pNum === 5) {
      insp.innerHTML = `<b>中宫 (5)</b>：山星 <b>${sel.m}</b>、向星 <b>${sel.w}</b>、运星 <b>${sel.y}</b>（立极之所，八宅不配游年星）。`;
    } else {
      const g = guaByLuoShu[pNum];
      const bz = DATA.bazhaiMatrix[m.palaceKey][g.key];
      const heshiM = sel.m + sel.y === 10 ? '（山运合十）' : '';
      const heshiW = sel.w + sel.y === 10 ? '（向运合十）' : '';
      insp.innerHTML =
        `<b>${g.dir} · 洛书 ${pNum} 宫</b>：山星 <b>${sel.m}</b>${heshiM}、向星 <b>${sel.w}</b>${heshiW}、运星 <b>${sel.y}</b>；` +
        `在 ${sitGua.name}宅八宅中为 <b>${bz.name}（${bz.auspicious ? '四吉星' : '四凶星'}）</b>` +
        `（XOR 掩码 <code>${sitGua.bits} ⊕ ${g.bits} = ${bz.mask}</code>）。`;
    }
  }

  function renderAuditSection() {
    const ming = getMingInfo(state.birthYear, state.gender);
    const m = mountainById[state.mountainId];
    const { chart } = getActiveChart();
    const verdictEl = document.getElementById('auditVerdict');
    const recEl = document.getElementById('auditRecommendations');

    let verdictHtml = '';
    if (state.period === 9 && ming.isEast) {
      verdictHtml += `
        <div class="verdict-box verdict-unsat">
          <div class="verdict-head">
            <span class="verdict-title">九运东四命正向开门：UNSAT（数学无解）</span>
            <span class="mono-tag">Audit.period9_east_frontDoor_impossible</span>
          </div>
          <p class="verdict-body">
            Lean 4 已机器证明：九运（2024–2043）中，东四命（当前为 <b>${ming.guaName}命</b>）<b>不存在任何坐山</b>同时满足“东四宅 + 正向八宅吉门 + 玄空无伏吟反吟”。
            原因：东四宅仅坎/离正向为吉（延年），但坎离轴 6 山在九运 100% 遇五黄入中触发全局伏吟或反吟。
          </p>
        </div>
      `;
    } else if (state.period === 9 && !ming.isEast) {
      verdictHtml += `
        <div class="verdict-box verdict-sat">
          <div class="verdict-head">
            <span class="verdict-title">九运西四命正向开门：SAT（精确存在 6 座黄金坐向）</span>
            <span class="mono-tag">Audit.period9_west_golden_exact</span>
          </div>
          <p class="verdict-body">
            Lean 4 已机器证明：九运中，西四命（当前为 <b>${ming.guaName}命</b>）满足“西四宅 + 正向生气大吉 + 无伏吟反吟 + 坐向无五黄”的坐山恰好为艮坤轴 6 座（旺财 3 座 + 旺丁 3 座）。
          </p>
        </div>
      `;
    } else {
      verdictHtml += `
        <div class="verdict-box verdict-info">
          <div class="verdict-head">
            <span class="verdict-title">${state.period}运 跨流派审计（180 年大满贯定理生效）</span>
            <span class="mono-tag">Audit.grandSlam_impossible_180_years</span>
          </div>
          <p class="verdict-body">
            当前查看 <b>${state.period}运（${periodRangeText(state.period)}）</b>。Lean 4 已证明：纵观全九运 180 年（216 局），
            同时具备“旺山旺向 + 全盘合十 + 无伏吟反吟 + 八宅正向吉门”的超级大满贯局为 <b>0 局</b>；切换到 <b>9运</b> 可查看当下 2024–2043 专属最优方案。
          </p>
        </div>
      `;
    }

    if (state.period === 9 && chart.isAnyHeShi) {
      verdictHtml += `
        <div class="verdict-box verdict-unsat" style="margin-top:8px">
          <div class="verdict-head">
            <span class="verdict-title">九运合十与正向吉门冲突</span>
            <span class="mono-tag">Audit.period9_heShi_vs_frontDoor</span>
          </div>
          <p class="verdict-body">
            当前 <b>${m.pairName}</b> 虽具玄空全盘合十，但 Lean 4 已证明九运全部 4 个合十局（巽/巳/乾/亥）正向在八宅中必犯<b>祸害凶星</b>，建议改择旁门纳气。
          </p>
        </div>
      `;
    }
    verdictEl.innerHTML = verdictHtml;

    // Recommendations for Period 9
    if (state.period !== 9) {
      recEl.innerHTML = '';
      return;
    }

    let recHtml = '';
    if (ming.isEast) {
      recHtml += `<div class="rec-heading">九运东四命·旁门破局最优解（定理 <code>period9_east_sideDoor_exists</code>，点击一键看盘）：</div>`;
      recHtml += `<div class="rec-list">`;
      DATA.period9EastSideDoors.forEach(item => {
        const isOn = state.mountainId === item.mountainId && state.highlightDoorKey === item.doorKey;
        recHtml += `
          <button type="button" class="rec-item ${isOn ? 'active' : ''}" data-rec-mid="${item.mountainId}" data-rec-door="${item.doorKey}">
            <div class="rec-item-top">
              <span>${item.pairName}</span>
              <span class="mono-tag">旁门：${item.doorName}</span>
            </div>
            <div class="rec-item-sub">${item.pattern} · 八宅 ${item.bazhaiStar}(吉) · 门位向星 ${item.waterStar}</div>
          </button>
        `;
      });
      recHtml += `</div>`;
    } else {
      recHtml += `<div class="rec-heading">九运西四命·正向黄金解（艮坤轴 6 座，点击一键看盘）：</div>`;
      recHtml += `<div class="rec-list">`;
      DATA.period9WestGoldenIds.forEach(mid => {
        const gm = mountainById[mid];
        const gc = getChartRecord(9, mid).shen;
        const isOn = state.mountainId === mid && !state.highlightDoorKey;
        recHtml += `
          <button type="button" class="rec-item ${isOn ? 'active' : ''}" data-rec-mid="${mid}" data-rec-door="">
            <div class="rec-item-top">
              <span>${gm.pairName}</span>
              <span class="mono-tag">${gc.pattern}</span>
            </div>
            <div class="rec-item-sub">西四宅 · 正向生气(大吉) · 无伏反吟 · 坐向无五黄</div>
          </button>
        `;
      });
      recHtml += `</div>`;

      recHtml += `<div class="rec-heading">九运西四命·含“合十”旁门精选（可避正向祸害）：</div>`;
      recHtml += `<div class="rec-list">`;
      DATA.period9WestSideDoors.filter(x => x.tags.length > 0).forEach(item => {
        const isOn = state.mountainId === item.mountainId && state.highlightDoorKey === item.doorKey;
        recHtml += `
          <button type="button" class="rec-item ${isOn ? 'active' : ''}" data-rec-mid="${item.mountainId}" data-rec-door="${item.doorKey}">
            <div class="rec-item-top">
              <span>${item.pairName} [${item.tags.join(',')}]</span>
              <span class="mono-tag">旁门：${item.doorName}</span>
            </div>
            <div class="rec-item-sub">${item.pattern} · 八宅 ${item.bazhaiStar}(吉) · 门位向星 ${item.waterStar}</div>
          </button>
        `;
      });
      recHtml += `</div>`;
    }
    recEl.innerHTML = recHtml;

    recEl.querySelectorAll('.rec-item').forEach(btn => {
      btn.addEventListener('click', () => {
        const mid = Number(btn.dataset.recMid);
        const doorKey = btn.dataset.recDoor || null;
        jumpToChart(9, mid, doorKey);
      });
    });
  }

  function jumpToChart(period, mountainId, doorKey = null) {
    const m = mountainById[mountainId];
    const opp = mountainById[m.oppositeId];
    state.period = period;
    state.mountainId = mountainId;
    state.facingDeg = opp.centerDeg;
    state.highlightDoorKey = doorKey;
    state.selectedPalace = doorKey ? guaByKey[doorKey].luoShu : m.oppositePalaceStar;
    document.getElementById('buildYear').value = Math.min(2043, 1864 + (period - 1) * 20 + 1);
    switchTab('workbench');
    renderAllWorkbench();
    window.scrollTo({ top: 0, behavior: 'smooth' });
  }

  function renderAllWorkbench() {
    renderMingBanner();
    renderPeriodPills();
    renderAngleControls();
    renderCompass();
    renderSummaryAndGrid();
    renderAuditSection();
  }

  // ==================== TAB 2: EXPLORER ====================
  function renderPeriodBars() {
    const el = document.getElementById('periodBars');
    el.innerHTML = DATA.periodStats.map(s => {
      const isDeg = s.period === 1 || s.period === 5 || s.period === 9;
      const pct = v => `${(v / 24) * 100}%`;
      return `
        <div class="pbar-col ${isDeg ? 'degenerate' : ''}">
          <div class="pbar-stack" title="旺山旺向:${s.wangShanWangXiang} 上山下水:${s.shangShanXiaShui} 双星会坐:${s.shuangXingHuiZuo} 双星会向:${s.shuangXingHuiXiang}">
            <div class="seg-wswx" style="height:${pct(s.wangShanWangXiang)}"></div>
            <div class="seg-ssxs" style="height:${pct(s.shangShanXiaShui)}"></div>
            <div class="seg-sxhz" style="height:${pct(s.shuangXingHuiZuo)}"></div>
            <div class="seg-sxhx" style="height:${pct(s.shuangXingHuiXiang)}"></div>
          </div>
          <div class="pbar-label">${s.period}运</div>
          <div class="pbar-nums">${s.wangShanWangXiang}/${s.shangShanXiaShui}/${s.shuangXingHuiZuo}/${s.shuangXingHuiXiang}</div>
        </div>
      `;
    }).join('');
  }

  function renderDilemmaAndPolicyTables() {
    const dt = document.getElementById('dilemmaTable');
    dt.innerHTML = `
      <thead><tr><th>元运</th><th>坐向</th><th>正向八宅</th><th>玄空特殊局</th><th>必付代价</th></tr></thead>
      <tbody>
        ${DATA.wangHeShiDilemma.map(r => `
          <tr class="clickable" data-p="${r.period}" data-m="${r.mountainId}">
            <td><b>${r.period}运</b></td>
            <td>${r.pairName}</td>
            <td>${r.frontDoorStar}</td>
            <td>${r.tags.join('、')}</td>
            <td style="color:var(--vermilion);font-weight:600">${r.cost}</td>
          </tr>
        `).join('')}
      </tbody>
    `;
    dt.querySelectorAll('tr.clickable').forEach(tr =>
      tr.addEventListener('click', () => jumpToChart(Number(tr.dataset.p), Number(tr.dataset.m)))
    );

    const pt = document.getElementById('policyDiffTable');
    pt.innerHTML = `
      <thead><tr><th>元运</th><th>坐向</th><th>沈氏（随原山）</th><th>五黄一律顺飞</th></tr></thead>
      <tbody>
        ${DATA.policyDiffs.map(r => `
          <tr class="clickable ${r.period === 9 ? 'highlight-row' : ''}" data-p="${r.period}" data-m="${r.mountainId}">
            <td><b>${r.period}运</b></td>
            <td>${r.pairName}</td>
            <td>${r.shenPattern} <small style="color:var(--ink-muted)">${r.shenTags.join('/')}</small></td>
            <td>${r.fwdPattern} <small style="color:var(--ink-muted)">${r.fwdTags.join('/')}</small></td>
          </tr>
        `).join('')}
      </tbody>
    `;
    pt.querySelectorAll('tr.clickable').forEach(tr =>
      tr.addEventListener('click', () => jumpToChart(Number(tr.dataset.p), Number(tr.dataset.m)))
    );
  }

  function renderAllChartsTable() {
    const fp = document.getElementById('filterPeriod').value;
    const fpat = document.getElementById('filterPattern').value;
    const fgrp = document.getElementById('filterGroup').value;
    const fsp = document.getElementById('filterSpecial').value;

    const rows = [];
    for (let p = 1; p <= 9; p++) {
      if (fp !== 'all' && Number(fp) !== p) continue;
      for (let mid = 0; mid < 24; mid++) {
        const rec = getChartRecord(p, mid);
        const m = mountainById[mid];
        const c = rec.shen;
        if (fpat !== 'all' && c.patternKey !== fpat) continue;
        if (fgrp === 'east' && !m.isEast) continue;
        if (fgrp === 'west' && m.isEast) continue;
        if (fsp === 'heshi' && !c.isAnyHeShi) continue;
        if (fsp === 'sanban' && !c.tags.some(t => t.includes('三般卦'))) continue;
        if (fsp === 'fufan' && c.noGlobalFuFanYin) continue;
        if (fsp === 'diff' && !rec.policyDiff) continue;
        rows.push({ p, m, rec, c });
      }
    }

    document.getElementById('explorerCount').textContent = `${rows.length} / 216 局`;
    const tb = document.getElementById('allChartsTable');
    tb.innerHTML = `
      <thead>
        <tr>
          <th>元运</th><th>坐向</th><th>宅属</th><th>山/向入中</th>
          <th>玄空四大格局</th><th>正向八宅</th><th>特殊格局</th><th>分歧</th>
        </tr>
      </thead>
      <tbody>
        ${rows.map(({ p, m, rec, c }) => `
          <tr class="clickable" data-p="${p}" data-m="${m.id}">
            <td><b>${p}运</b></td>
            <td>${m.pairName} <small style="color:var(--ink-muted)">(${m.dragon}元)</small></td>
            <td>${m.palaceName}宅·${m.isEast ? '东' : '西'}四</td>
            <td style="font-family:var(--mono)">山${c.mCenter}${c.mForward ? '顺' : '逆'} 向${c.wCenter}${c.wForward ? '顺' : '逆'}</td>
            <td><b>${c.pattern}</b></td>
            <td style="color:${m.frontDoorAuspicious ? 'var(--jade)' : 'var(--vermilion)'}">${m.frontDoorStar}${m.frontDoorAuspicious ? '(吉)' : '(凶)'}</td>
            <td>${c.tags.join('、') || '—'}</td>
            <td>${rec.policyDiff ? '<span class="badge badge-warn">分歧</span>' : '一致'}</td>
          </tr>
        `).join('')}
      </tbody>
    `;
    tb.querySelectorAll('tr.clickable').forEach(tr =>
      tr.addEventListener('click', () => jumpToChart(Number(tr.dataset.p), Number(tr.dataset.m)))
    );
  }

  // ==================== TAB 3: MUSEUM ====================
  function renderLuoShuToy() {
    const g = state.luoShuGrid;
    const toyEl = document.getElementById('luoshuToy');
    let html = '';
    for (let r = 0; r < 3; r++) {
      for (let c = 0; c < 3; c++) {
        const cls = (r === 1 && c === 1) ? 'center' : ((r !== 1 && c !== 1) ? 'corner' : '');
        html += `<div class="toy-cell ${cls}">${g[r][c]}</div>`;
      }
    }
    toyEl.innerHTML = html;

    const sums = [
      g[0][0] + g[0][1] + g[0][2],
      g[1][0] + g[1][1] + g[1][2],
      g[2][0] + g[2][1] + g[2][2],
      g[0][0] + g[1][0] + g[2][0],
      g[0][1] + g[1][1] + g[2][1],
      g[0][2] + g[1][2] + g[2][2],
      g[0][0] + g[1][1] + g[2][2],
      g[0][2] + g[1][1] + g[2][0]
    ];
    const all15 = sums.every(s => s === 15);
    const stepStr = state.luoShuSteps.length ? state.luoShuSteps.join(' → ') : '恒等变换 (id)';
    document.getElementById('luoshuStatus').textContent =
      `变换：${stepStr} | 八线之和皆为 15：${all15 ? '✓ 成立' : '✕'}`;
  }

  function setupMuseum() {
    renderLuoShuToy();
    document.getElementById('btnRot90').addEventListener('click', () => {
      const g = state.luoShuGrid;
      state.luoShuGrid = [
        [g[2][0], g[1][0], g[0][0]],
        [g[2][1], g[1][1], g[0][1]],
        [g[2][2], g[1][2], g[0][2]]
      ];
      state.luoShuSteps.push('rot90');
      renderLuoShuToy();
    });
    document.getElementById('btnTranspose').addEventListener('click', () => {
      const g = state.luoShuGrid;
      state.luoShuGrid = [
        [g[0][0], g[1][0], g[2][0]],
        [g[0][1], g[1][1], g[2][1]],
        [g[0][2], g[1][2], g[2][2]]
      ];
      state.luoShuSteps.push('transpose');
      renderLuoShuToy();
    });
    document.getElementById('btnResetLuoShu').addEventListener('click', () => {
      state.luoShuGrid = DATA.luoShu.map(r => [...r]);
      state.luoShuSteps = [];
      renderLuoShuToy();
    });

    // BaZhai XOR lab
    const selA = document.getElementById('xorGuaA');
    const selB = document.getElementById('xorGuaB');
    const opts = DATA.guas.map(g =>
      `<option value="${g.key}">${g.symbol} ${g.name}（${g.bits} · ${g.isEast ? '东四' : '西四'}）</option>`
    ).join('');
    selA.innerHTML = opts;
    selB.innerHTML = opts;
    selA.value = 'xun';
    selB.value = 'qian';

    function updateXor() {
      const a = guaByKey[selA.value];
      const b = guaByKey[selB.value];
      const res = DATA.bazhaiMatrix[a.key][b.key];
      const phiA = a.bits[1] !== a.bits[2] ? 1 : 0;
      const phiB = b.bits[1] !== b.bits[2] ? 1 : 0;
      const phiMask = res.mask[1] !== res.mask[2] ? 1 : 0;
      document.getElementById('xorCalc').innerHTML = `
        <div>A = ${a.symbol} ${a.name} : <b>${a.bits}</b> &nbsp;(φ = 中⊕初 = ${phiA} → ${a.isEast ? '东四陪集' : '西四子群 H'})</div>
        <div>B = ${b.symbol} ${b.name} : <b>${b.bits}</b> &nbsp;(φ = 中⊕初 = ${phiB} → ${b.isEast ? '东四陪集' : '西四子群 H'})</div>
        <div style="border-top:1px dashed var(--border-strong);margin:4px 0;padding-top:4px">
          A ⊕ B = <b style="color:var(--vermilion)">${res.mask}</b> &nbsp;⇒&nbsp; 《大游年歌》：
          <b style="color:${res.auspicious ? 'var(--jade)' : 'var(--vermilion)'}">${res.name}（${res.auspicious ? '四吉星' : '四凶星'}）</b>
        </div>
        <div style="font-size:12px;color:var(--ink-muted)">
          校验：φ(A ⊕ B) = ${phiMask} = ${phiA} ⊕ ${phiB} ⇒ ${phiMask === 0 ? '落入子群 H（必吉！）' : '落入非零陪集（必凶！）'}
        </div>
      `;
    }
    selA.addEventListener('change', updateXor);
    selB.addEventListener('change', updateXor);
    updateXor();

    // WuXing list
    document.getElementById('wuxingList').innerHTML = DATA.wuxing.map(w => `
      <div class="wx-row">
        <span><b>${w.name}</b> 克 <b>${w.ke}</b></span>
        <span class="wx-bridge">唯一通关：${w.tongguan}（${w.name}生${w.tongguan}，${w.tongguan}生${w.ke}）</span>
      </div>
    `).join('');

    // Theorems table
    document.getElementById('theoremCount').textContent = `共 ${DATA.theorems.length} 条核心定理`;
    document.getElementById('theoremsTable').innerHTML = `
      <thead><tr><th>模块文件</th><th>Lean 4 定理名</th><th>公理依赖</th><th>机器证明结论</th></tr></thead>
      <tbody>
        ${DATA.theorems.map(t => `
          <tr>
            <td><code>${t.file}</code></td>
            <td><code>${t.name}</code></td>
            <td><span class="badge ${t.axioms.includes('Pure') ? 'badge-good' : 'badge-neutral'}">${t.axioms}</span></td>
            <td style="white-space:normal;min-width:280px">${t.desc}</td>
          </tr>
        `).join('')}
      </tbody>
    `;
  }

  // ==================== INPUT LISTENERS ====================
  document.getElementById('birthYear').addEventListener('input', e => {
    const v = Number(e.target.value);
    if (Number.isFinite(v) && v >= 1) {
      state.birthYear = v;
      renderAllWorkbench();
    }
  });

  document.querySelectorAll('.chip[data-birth]').forEach(btn => {
    btn.addEventListener('click', () => {
      state.birthYear = Number(btn.dataset.birth);
      document.getElementById('birthYear').value = state.birthYear;
      renderAllWorkbench();
    });
  });

  document.querySelectorAll('#genderSeg .seg-btn').forEach(btn => {
    btn.addEventListener('click', () => {
      document.querySelectorAll('#genderSeg .seg-btn').forEach(b => b.classList.remove('active'));
      btn.classList.add('active');
      state.gender = btn.dataset.gender;
      state.highlightDoorKey = null;
      renderAllWorkbench();
    });
  });

  document.getElementById('buildYear').addEventListener('input', e => {
    const v = Number(e.target.value);
    if (Number.isFinite(v) && v >= 1864 && v <= 2043) {
      state.period = periodFromYear(v);
      state.highlightDoorKey = null;
      renderAllWorkbench();
    }
  });

  function setFacingDeg(deg) {
    const clean = ((Math.round(Number(deg)) % 360) + 360) % 360;
    state.facingDeg = clean;
    state.highlightDoorKey = null;
    renderAllWorkbench();
  }

  document.getElementById('facingDeg').addEventListener('input', e => setFacingDeg(e.target.value));
  document.getElementById('facingDegNum').addEventListener('input', e => {
    if (e.target.value !== '') setFacingDeg(e.target.value);
  });

  document.querySelectorAll('#policySeg .seg-btn').forEach(btn => {
    btn.addEventListener('click', () => {
      document.querySelectorAll('#policySeg .seg-btn').forEach(b => b.classList.remove('active'));
      btn.classList.add('active');
      state.policy = btn.dataset.policy;
      renderSummaryAndGrid();
      renderAuditSection();
    });
  });

  ['filterPeriod', 'filterPattern', 'filterGroup', 'filterSpecial'].forEach(id => {
    document.getElementById(id).addEventListener('change', renderAllChartsTable);
  });

  // Initial render
  renderAllWorkbench();
  renderPeriodBars();
  renderDilemmaAndPolicyTables();
  renderAllChartsTable();
  setupMuseum();
})();
