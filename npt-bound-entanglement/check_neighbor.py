"""Run the same independent verifier on the second full certificate."""
import check_four as v

if __name__ == '__main__':
    v.SOURCE=v.SOURCE.with_name('cert_k4_d3_t2489_5000.pkl.xz')
    v.T=v.Q(2489,5000)
    v.HASH='331c0d1a5e5bdb0ac0841ac37c3c85f420a74f3e20b15f95dd8e687ab9ab2c07'
    v.check('neighbor.json')
