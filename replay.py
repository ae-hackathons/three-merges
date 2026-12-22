"""Replay compiled project modules with Indago's independent Lean checker."""
import json
import os
import pathlib
import subprocess
import sys
import tempfile

root = pathlib.Path(__file__).resolve().parent
order = ['ThreeMerges.' + s for s in ('Core','First','Charge','Rounds','Bound','Model','Witness')] + ['ThreeMerges']
order += ['FourMerges.' + s for s in ['Framework', 'Stack', 'Groups', 'General', 'Repeat', 'Half', 'Cross', 'Model', 'Upgrade', 'Costs', 'Strong', 'Side', 'Collision', 'Supply', 'Shared', 'Reflect', 'Reverse', 'Runs', 'Unpaid', 'Double', 'Boxes', 'Corners', 'Touch', 'Edges', 'Budget', 'TurnCosts', 'Turn', 'Chain', 'Link', 'Join', 'ChainSort', 'ChainCosts', 'ChainBound', 'Reduction', 'Priority', 'Match', 'LastLetter', 'LeftRun', 'RightRun', 'Switch', 'Narrow', 'Short', 'BothRuns', 'Original', 'Unused', 'Stock', 'StockCost', 'Mixed', 'Shield', 'Room', 'Joint', 'Prefix', 'RowCost', 'Slots', 'EdgesLeft', 'Universal', 'Contest', 'Different', 'Column', 'RightColumn', 'TailSmall', 'TailCount', 'Neighbor', 'Spend', 'Lead', 'Triple', 'TriplesBound', 'SelfSlots', 'SelfBound', 'Extension', 'ExternalSide', 'ExternalCount', 'ExternalSort', 'ExternalPay', 'BackPay', 'LoopCost', 'ExternalLow', 'ExternalHigh', 'Patterns', 'SelfColumn', 'SelfPay', 'SelfPair', 'SelfTall', 'SelfExtension', 'Front', 'FrontFees', 'FrontPair', 'FrontThird', 'FrontAll', 'LastPattern', 'LastKinds', 'LastFree', 'LastShared', 'LastNormal', 'LastCharge', 'LastBack', 'LastBoth', 'Optimal', 'Four', 'Certificate', 'Exact']] + ['FourMerges']
args = [m + '=' + str(root/'.lake/build/lib/lean'/(m.replace('.', '/')+'.olean')) for m in order]
lean = subprocess.check_output(['lake', 'env', 'which', 'lean'], cwd=root, text=True).strip()
libs = [str(p.resolve()) for p in root.glob('.lake/packages/*/.lake/build/lib/lean')]
with tempfile.TemporaryDirectory() as work:
    proc = subprocess.run([lean, '-Dlinter.deprecated=false', '--run',
                           str(pathlib.Path(sys.argv[1]).resolve()), *args],
                          cwd=work, check=True, stdout=subprocess.PIPE,
                          env=dict(os.environ, LEAN_PATH=os.pathsep.join(libs)))
if len(sys.argv) > 2:
    pathlib.Path(sys.argv[2]).write_bytes(proc.stdout)
modules = json.loads(proc.stdout)['modules']
assert set(order) == {m['module'] for m in modules}
count = 0
for m in modules:
    assert not m['rejections'], m['module']
    for d in m['declarations']:
        assert not d.get('kernel_error'), d['name']
        assert d['kind'] != 'axiom', d['name']
        if d['kind'] == 'theorem':
            count += 1
            assert set(d['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}, d['name']
            print((d['name'] + ' ' + ', '.join(sorted(d['axioms']))).rstrip())
assert count > 0
print(len(modules), 'modules,',count,'theorems, zero rejections, zero kernel errors.')
