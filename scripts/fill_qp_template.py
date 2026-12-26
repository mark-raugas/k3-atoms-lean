"""fill_qp_template.py TEMPLATE DATA > OUT: replace @@NAME@@ by the block
'-- NAME' of the gen_qp_data.py output (alpha/beta renamed to α/β)."""
import re, sys
tmpl, data = open(sys.argv[1]).read(), open(sys.argv[2]).read()
blocks, cur, buf = {}, None, []
for line in data.splitlines():
    if line.startswith('-- '):
        if cur: blocks[cur] = '\n'.join(buf).strip('\n')
        cur, buf = line[3:].split(' (')[0].split(':')[0].strip(), []
    else:
        buf.append(line)
if cur: blocks[cur] = '\n'.join(buf).strip('\n')
def sub(m):
    b = blocks[m.group(1)].replace('alpha', 'α').replace('beta', 'β')
    return b
sys.stdout.write(re.sub(r'@@([^@]+)@@', sub, tmpl))
