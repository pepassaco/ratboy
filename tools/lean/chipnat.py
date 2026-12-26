# SPDX-License-Identifier: GPL-2.0-only.
# Writes the naturality theorems of the console specifications under a change of the chips' states
# (the display unit's and the sound unit's):
#   Machine/ChipNat.lean    (namespace Nat)   the operations agree completely;
#   Machine/RenderNat.lean  (namespace RNat)  all but the render switch's reading (`render`);
#   Machine/VideoNat.lean   (namespace NatW)  all but drawing and painting (`paint`, `dot`,
#                                             `sync_ahead`).
# Each file gets the functions its users need (ROOTS) and those they call. A theorem of RNat or
# NatW whose statement would be that of Nat's is exported from Nat instead. After using a theorem of
# a new function, add the function to ROOTS. Run from the repository root.
import re, io

MODS = ['GbClock', 'GbDmaMachine', 'GbBusMachine', 'GbCycle', 'GbBoot', 'GbPower']

def names(text):
    return ['%s.%s' % (p.split(':')[0], n) for p in text.split(';') if p.strip()
            for n in p.split(':')[1].split()] if text else []

def roots(table):
    return ['%s.%s' % (m, n) for m, ns in table.items() for n in ns.split()]

ROOTS = {
    'Nat': roots({
        'GbBusMachine': 'hidden read_other reads',
        'GbClock': 'apu_dot counter_t crystal frame_dot m_cycle_tail run_t take_ppu_irqs ticked',
        'GbCycle': '''access_data accessed before_access body_after body_runs buttons_set complete_cpu
            cut dma_stepped dmg_oam_bug m_cycle m_cycle_hdma m_cycle_sent off_cycle resume_step
            service_start tail_resumed window_done woken_cycle''',
        'GbDmaMachine': 'copy_if hdma_finish',
        'GbPower': 'power_up'}),
    'RNat': roots({
        'GbCycle': 'body_after body_runs m_cycle m_cycle_hdma m_cycle_sent powered_cycle',
        'GbPower': 'power_up'}),
    'NatW': roots({
        'GbBusMachine': '''cart_written conflict_write cpu_read div_written dma_written hram_written
            if_stored if_timed joypad_write ppu_register_written ppu_written sb_written
            serial_written timer_written wram_written write_ff50 write_hdma_port write_latch
            write_unusable reads''',
        'GbClock': '''ack_latched apu_dot clear_if count_vblank counter_t crystal frame_counted
            latch_serial_g m_cycle_tail release_held take_ppu_irqs ticked''',
        'GbCycle': '''access_data before_access body_runs buttons_set clock_cpu cpu_acked cut
            dma_stepped dmg_oam_bug off_cycle prologue rendered resume_step service_start stall_step
            tail_resumed window_done woken_cycle''',
        'GbDmaMachine': 'after_clock copy_if hdma_finish',
        'GbPower': 'power_up'})}

# The fields of the display operations each family does not assume to agree.
DROPPED = {'Nat': [], 'RNat': ['render'], 'NatW': ['paint', 'dot', 'sync_ahead']}
TACTIC = {'Nat': 'chip_nat', 'RNat': 'render_nat', 'NatW': 'video_nat'}
# The hand-written proofs of `cycle` and friends each family has.
CYCLE = {'Nat': ['cycle', 'cycle_sent', 'cycle_video'], 'RNat': ['cycle', 'cycle_sent'], 'NatW': []}
CYCLE_ROOTS = {'cycle': ['GbCycle.powered_cycle', 'GbCycle.buttons_set', 'GbCycle.cut'],
               'cycle_sent': ['GbCycle.m_cycle_sent'], 'cycle_video': ['GbCycle.switched']}
# Proved in the chunks of the hand-written file (recursion, or a shape the script does not do) or
# as part of the whole cycle.
HAND = {'GbClock.ticks_n', 'GbClock.run_t', 'GbBusMachine.reads', 'GbCycle.cycle',
        'GbCycle.cycle_sent', 'GbCycle.settled', 'GbCycle.cycle_video', 'GbCycle.cycle_video_sent'}

def read(path):
    return io.open(path, encoding='utf-8').read()

def split_arrows(t):
    out, depth, cur = [], 0, ''
    for c in t:
        if c in '([{': depth += 1
        if c in ')]}': depth -= 1
        if c == '→' and depth == 0:
            out.append(cur.strip()); cur = ''
        else:
            cur += c
    out.append(cur.strip())
    return out

SPEC = {m: read('lean/RatboyModel/Spec/%s.lean' % m) for m in MODS}
TYPES = {'%s.%s' % (m, d.group(1)): split_arrows(d.group(2)) for m in MODS
         for d in re.finditer(r'^def (\S+) \{P A : Type\} : (.*)$', SPEC[m], re.M)}

def call_graph():
    bodies, opened = {}, {}
    for mod in MODS:
        op = {}
        for m in re.finditer(r'^open RatboyModel\.Spec\.(\w+) \(([^)]*)\)', SPEC[mod], re.M):
            for n in m.group(2).split():
                op[n] = '%s.%s' % (m.group(1), n)
        parts = re.split(r'^def ', SPEC[mod], flags=re.M)[1:]
        for p in parts:
            bodies['%s.%s' % (mod, p.split(None, 1)[0])] = (mod, p)
        opened[mod] = (op, {p.split(None, 1)[0] for p in parts})
    graph = {}
    for key, (mod, p) in bodies.items():
        op, local = opened[mod]
        deps = graph[key] = set()
        for t in re.findall(r"[A-Za-z_][A-Za-z_0-9.'«»]*", p):
            if '.' in t:
                cand = '.'.join(t.split('.')[-2:])
                if cand in bodies: deps.add(cand)
            elif t in local and '%s.%s' % (mod, t) != key:
                deps.add('%s.%s' % (mod, t))
            elif op.get(t) in bodies:
                deps.add(op[t])
    return graph

GRAPH = call_graph()

def closure(rs):
    seen, todo = set(), list(rs)
    while todo:
        k = todo.pop()
        if k not in seen:
            seen.add(k)
            todo.extend(GRAPH.get(k, ()))
    return seen

CHIPS = ('GbCore P A', 'GbBusReads P A', 'GbApuOps A', 'GbPpuPort P', 'GbPpuCore P', 'P', 'A')
def has_chips(key):
    return any(x in CHIPS for x in TYPES[key])

def own(ns, key):
    """Does the family `ns` need its own theorem about `key`, or is it Nat's?"""
    ty = TYPES[key]
    if ns == 'Nat': return True
    if ns == 'RNat': return 'GbPpuPort P' in ty
    return 'GbPpuPort P' in ty or 'GbPpuCore P' in ty

def short(key):
    mod, name = key.split('.', 1)
    return '%s_%s' % (mod, name.strip('«»'))

def theorem(ns, key):
    ty = TYPES[key]
    args, ret = ty[:-1], ty[-1]
    binders, lhs, rhs = [], [], []
    dicts = {'GbApuOps A': ('oB', 'oA'), 'GbPpuPort P': ('xB', 'xA'), 'GbPpuCore P': ('cB', 'cA'),
             'GbBusReads P A': ('rB', 'rA')}
    for i, t in enumerate(args):
        x = 'x%d' % i
        if t == 'GbCore P A':
            binders.append('(%s : GbCore P A)' % x); lhs.append('(mapC f h %s)' % x); rhs.append(x)
        elif t in dicts:
            lhs.append(dicts[t][0]); rhs.append(dicts[t][1])
        elif t in ('A', 'P'):
            m = 'h' if t == 'A' else 'f'
            binders.append('(%s : %s)' % (x, t)); lhs.append('(%s %s)' % (m, x)); rhs.append(x)
        else:
            binders.append('(%s : %s)' % (x, t)); lhs.append(x); rhs.append(x)
    l = ' '.join([key] + lhs); r = ' '.join([key] + rhs)
    if ret == 'GbCore P A':
        r = 'mapC f h (%s)' % r
    elif ret == 'A':
        r = 'h (%s)' % r
    elif ret == 'P':
        r = 'f (%s)' % r
    return '@[simp] theorem %s %s :\n    %s = %s := by\n  %s f h %s\n' % (
        short(key), ' '.join(binders), l, r, TACTIC[ns], key)

HEAD = read('tools/lean/chipnat_head.lean')
CHUNKS = {}
for part in re.split(r'^-- @', read('tools/lean/chipnat_hand.lean'), flags=re.M)[1:]:
    key, text = part.split('\n', 1)
    CHUNKS[key.strip()] = text

def block(start):
    """The paragraph of the head file that begins with `start`."""
    i = HEAD.index(start)
    return HEAD[i:HEAD.index('\n\n', i) + 1]

def adapt(ns, s):
    """Text written for `Nat`, moved to the family `ns`."""
    if ns == 'Nat': return s
    for f in DROPPED[ns]:
        s = re.sub(r'\n  %s : [^\n]*' % f, '', s)
        s = re.sub(r'(Port|Core)Agrees\.%s \(f := \$p:ident\), ' % f, '', s)
    shared = r'mapC_\w+|mk_fold|write_if_ahead_le|Reads'
    shared += '|early_woken_nat|early_woken|early_wake_eq'
    if ns == 'RNat': shared += '|CoreAgrees'
    s = re.sub(r'(?<![\w.])(%s|Agrees)\b' % shared, r'Nat.\1', s)
    s = re.sub(r'(?<![\w.])mapC\b(?!_)', 'Nat.mapC', s)
    return s.replace('macro "chip_nat "', 'macro "%s "' % TACTIC[ns]).replace(
        'chip_nat f h', TACTIC[ns] + ' f h')

VARIABLES = ('variable {P Q A B : Type} {f : P → Q} {h : A → B} {oA : GbApuOps A} {oB : GbApuOps B}\n'
             '  {xA : GbPpuPort P} {xB : GbPpuPort Q} {cA : GbPpuCore P} {cB : GbPpuCore Q}\n')

INTRO = {
    'RNat': '''Every console specification that does not read the render switch commutes with a
change of the chips' states whose display operations agree on everything but that reading. So such a
function does not depend on how the switch is read (`RenderIrr.lean`).''',
    'NatW': '''Every console specification that neither draws nor paints commutes with a change of
the chips' states whose display operations agree on all but `paint`, `dot` and `sync_ahead`
(`VideoPair.lean`).'''}

def small_head(ns, exported):
    """The header of RNat and NatW: what they share with Nat is Nat's."""
    out = ['/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/\n'
           '-- Generated by tools/lean/chipnat.py. Edit that, not this file.\n'
           'import RatboyModel.Machine.ChipNat\n/-! %s -/\n' % INTRO[ns],
           'namespace Ratboy.Machine.Link.%s\n' % ns,
           'open RatboyModel.Spec RatboyModel.Spec.GbMachine\n', VARIABLES]
    lines = ['export Ratboy.Machine.Link.Nat (']
    for n in ['mapC', 'Agrees'] + exported:
        if len(lines[-1]) + len(n) > 98: lines.append('  ')
        lines[-1] += n + ' '
    out.append('\n'.join(l.rstrip() for l in lines) + ')\n')
    out.append(adapt(ns, block("/-- The display operations `GbPpuPort` agree")))
    if ns == 'NatW':
        out.append(adapt(ns, block('/-- The display operations `GbPpuCore` agree')))
    out.append('variable {rA : GbDmaMachine.GbBusReads P A} {rB : GbDmaMachine.GbBusReads Q B}\n')
    out.append('variable [Nat.Agrees h oA oB] [PortAgrees f xA xB] [%sCoreAgrees f cA cB]\n'
               % ('Nat.' if ns == 'RNat' else ''))
    ags = ['Nat.ag_' + x for x in 'tick read write div_reset set_double_speed pcm12 pcm34'.split()]
    out.append('attribute [local simp] %s\n  %s\n' % (' '.join(ags[:4]), ' '.join(ags[4:])))
    macro = HEAD[HEAD.index('/-- Unfold the specification'):]
    out.append(adapt(ns, macro.rstrip() + '\n'))
    return '\n'.join(out)

def generate(ns, path, extra):
    need = list(ROOTS[ns]) + extra
    for c in CYCLE[ns]:
        need += CYCLE_ROOTS[c]
    need = closure(need)
    mine = {k for k in need if k in TYPES and has_chips(k) and own(ns, k)}
    # the hand-written proofs name the theorems of their roots
    used = ROOTS[ns] + [k for c in CYCLE[ns] for k in CYCLE_ROOTS[c]]
    shared = [k for k in dict.fromkeys(used) if k not in mine]
    body, count = [], 0
    for mod in MODS:
        part = []
        for key in [k for k in TYPES if k.split('.')[0] == mod]:
            if key not in mine:
                continue
            if key == 'GbClock.early_wake' and ns == 'Nat':
                part.append(CHUNKS['early_woken'])
            if key in CHUNKS:
                part.append(adapt(ns, CHUNKS[key]))
            elif key not in HAND:
                part.append(theorem(ns, key))
                count += 1
        if not part:
            continue
        body.append('/-! ## `%s` -/\n' % mod)
        body.append('section\n' + '\n'.join(l for l in SPEC[mod].split('\n') if l.startswith('open ')) + '\n')
        if mod in ('GbBoot', 'GbPower'):
            body.append('open RatboyModel.Spec.GbBoot (GbBootChoice)\n')
        if mod in ('GbDmaMachine', 'GbBusMachine', 'GbCycle'):
            body.append(adapt(ns, 'variable [Reads f h rA rB]\n'))
        body += part
        body.append('end\n')
    if CYCLE[ns]:
        body.append('/-! ## The whole cycle -/\n\nsection\nopen RatboyModel.Spec.GbCycle\n')
        body.append(adapt(ns, 'variable (uA : GbCore P A → GbCore P A) (uB : GbCore Q B → GbCore Q B)\n'
                          '  (hu : ∀ s, uB (mapC f h s) = mapC f h (uA s))\n'))
        if ns == 'Nat':
            body.append(CHUNKS['settled'])
        else:
            body.append('open Ratboy.Machine.Link.Nat (settled_nat)\n')
        body += [adapt(ns, CHUNKS[c]) for c in CYCLE[ns]]
        body.append('end\n')
        body.append(''.join('#print axioms %s_nat\n' % c for c in CYCLE[ns]))
    head = HEAD if ns == 'Nat' else small_head(ns, [short(k) for k in shared])
    out = head + '\n' + '\n'.join(body) + '\nend Ratboy.Machine.Link.%s\n' % ns
    io.open(path, 'w', encoding='utf-8', newline='\n').write(re.sub(r'\n{3,}', '\n\n', out))
    print(path, count, 'theorems')

# what RNat and NatW take from Nat must be in Nat
FROM_NAT = [k for ns in ('RNat', 'NatW') for k in ROOTS[ns] if not own(ns, k)]
generate('Nat', 'lean/RatboyModel/Machine/ChipNat.lean', FROM_NAT)
generate('RNat', 'lean/RatboyModel/Machine/RenderNat.lean', [])
generate('NatW', 'lean/RatboyModel/Machine/VideoNat.lean', [])
