{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FirstSuspension where

-- Propagation of a p-primary calculation on S³, throughout the
-- range of the first occurrence. The induced equivalences on
-- p-torsion are restrictions of the indicated suspensions, so any
-- chosen generator is carried to its actual suspended class.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.MorphismProperties using
  (idGroupEquiv; compGroupEquiv; invGroupEquiv; compGroupHom; GroupEquiv→GroupHom)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StableStems.Range using (module Stem)
open import MultipleLift using (Divides; module By)
open import PrimeTransfer using (Reduced; module Along)
open import PrimaryVanishing using (Free)
open import FirstWordRange using (Units)
import PrimaryVanishing
import FirstWordRange

module Image (p : ℕ) {G H : Group₀} (c : Comm G) (d : Comm H)
  (f : GroupHom G H) (square : Divides p f) where
  module Source = Torsion G c p
  module Primary = Torsion H d p
  map = f

  abstract
    free : Free p G → Free p H
    free = PrimaryVanishing.At.along p f square

  module Given (h : Reduced p G) where
    module A = Along p {A = G} {B = H} c d f square h
    open A public using (equivalence; reduce) renaming (target to reduced)

    marked : (x : fst Source.group) → fst (fst (fst equivalence) x) ≡ fst f (fst x)
    marked x = refl

    chart : GroupEquiv (ℤGroup/ p) Source.group → GroupEquiv (ℤGroup/ p) Primary.group
    chart e = compGroupEquiv e equivalence

    abstract
      mere : T.∥ GroupEquiv (ℤGroup/ p) Source.group ∥₁ →
        T.∥ GroupEquiv (ℤGroup/ p) Primary.group ∥₁
      mere = T.map chart

module Wide (q : ℕ) (u : Units q) (t : ℕ) (h : 5 + t ≤ 4 · (2 + q)) where
  module W = FirstWordRange.Wide q u t h
  open W using (module D; p)
  module R = Stem (suc t)
  module Source = Torsion (D.G 0) (D.comm 0) p
  comm : (k : ℕ) → Comm (R.G k)
  comm = λ k → π'-comm (k + (suc t + suc t)) {A = S₊∙ (R.dimension k)}

  module Odd (r : ℕ) = Image p {G = D.G 0} {H = D.G r} (D.comm 0) (D.comm r) (D.E r) (W.transfer r)

  -- If 2r = k+t the r-th odd sphere is already stage k of
  -- the stable stem. Only the arithmetic indexing changes.
  module Match (r k : ℕ) (e : r · 2 ≡ k + t) where
    private
      abstract
        index : suc (r · 2 + (2 + t)) ≡ R.index k
        index = cong (λ j → suc (j + (2 + t))) e ∙ solveℕ!
        dimension : suc (r · 2 + 2) ≡ R.dimension k
        dimension = cong (λ j → suc (j + 2)) e ∙ solveℕ!

    bridge : GroupEquiv (D.G r) (R.G k)
    bridge = subst2 (λ n m → GroupEquiv (D.G r) (π'Gr n (S₊∙ m)))
      index dimension idGroupEquiv

  module Reach (r k : ℕ) (e : GroupEquiv (D.G r) (R.G k)) where
    private
      final = GroupEquiv→GroupHom e
      along = compGroupHom (D.E r) final
      lifting : Divides p along
      lifting = By.compose p (D.E r) final (W.transfer r) (By.equivalence p e)
    open Image p {G = D.G 0} {H = R.G k} (D.comm 0) (comm k) along lifting public

  private
    module Late = Match t t solveℕ!

  -- The odd stage 2t+3 lies in the stable range for every t.
  module Stable (k : ℕ) = Reach t k (compGroupEquiv Late.bridge
    (compGroupEquiv (invGroupEquiv (R.stabilize t)) (R.stabilize k)))

module Range (q : ℕ) (u : Units q) (t : ℕ) (h : t ≤ 2 + q · 2) =
  Wide q u t (FirstWordRange.first-range q t h)

module First (q : ℕ) (u : Units q) where
  module A = Range q u (2 + q · 2) ≤-refl
  open A public using (module Odd; module R; module Source)
  private
    module Start = A.Match (suc q) 0 refl

  -- At s = 2p−3 the initial stable sphere is itself odd.
  -- No inverse to a suspension is used in this comparison.
  module Sphere (k : ℕ) = A.Reach (suc q) k
    (compGroupEquiv Start.bridge (R.stabilize k))
