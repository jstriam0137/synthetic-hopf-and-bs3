{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthImage where

-- The two-primary calculation descends one sphere further. On the
-- first James fibre, repeated halving in the second fibre reduces the
-- image estimate to two coprime multiples of suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc) renaming (_·_ to _*_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; invGroupIso; GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (ImageBound; isPropImageBound; image-via; precompose-surjection)
open import StemThree.BoundTransfers using (image-precompose; group-equiv-bound)
open import StemThree.GroupImageBound using (extension-from-lift)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSixth using (sixth-stem)
open import SevenFibreHopf using (module Adj)
open import NineJamesRange using (pow2)
import FiveFibre
import FiveJames
import FiveComparison
import FiveCoextension
open import StemSeven.TorsionTransfer using (module Torsion)
import QuaternionicImage as Q
import DivisibleImage
import TenthSuspensions as E
open import OctonionicSquare using (module Tenth)
open import TenthDescent using (to-nine; image)

E₄ = suspMapπ'Hom {A = S₊∙ 4} 13
from-four = compGroupHom E₄ to-nine

times-three : ℕ → fst (E.A 3) → fst (E.A 9)
times-three n x = pos n ℤ[ E.A 9 ]· fst from-four (fst Q.E₃ x)

times-four : ℕ → fst (E.A 4) → fst (E.A 9)
times-four n x = pos n ℤ[ E.A 9 ]· fst from-four x

times-five : ℕ → fst (E.A 5) → fst (E.A 9)
times-five n x = pos n ℤ[ E.A 9 ]· fst to-nine x

private
  module A = Adj (S₊∙ 4) 13
  module Z = Adj (S₊∙ 8) 13
  module Sixth = Chart 1 (π'Gr 14 (S₊∙ 9)) (sixth-stem 1)
  output = compGroupHom A.up to-nine

module With (h : FiveFibre.James) (p : FiveFibre.Agreement h) where
  private
    module J = FiveFibre.On h p
    module C = FiveComparison.On h p
    module F = π'LES h
    module G = π'LES J.j
    d = G.B→fib 12
    i = G.A→B 13
    j = F.fib→A 13
    read = compGroupHom j output

  abstract
    -- Exactness at π₁₃(S⁴) and the ninth-stem injection make the
    -- boundary onto. Thus a half in the second fibre always lifts.
    boundary-onto : isSurjective d
    boundary-onto x = G.Ker-fib→A⊂Im-B→fib 12 x
      (J.bottom-injective C.comparison _
        (G.Im-fib→A⊂Ker-A→B 12 _ T.∣ x , refl ∣₁))

    -- The outer James homomorphism has exactly two values.
    hits : isSurjective (F.A→B 13)
    hits = C.onto (FiveCoextension.On.onto C.stage C.agreement)

    two : ImageBound 2 (fst (F.A→B 13))
    two = image-precompose (λ x → x) (fst (F.A→B 13))
      (group-equiv-bound (GroupIso→GroupEquiv (invGroupIso Z.adj)) Sixth.bound)

  private
    module Quotient = DivisibleImage.Exact i d (G.Ker-B→fib⊂Im-A→B 12)
      boundary-onto (J.halves C.comparison)

    abstract
      triangle : (a : fst (E.A 4)) → fst E₄ a ≡ fst A.up (fst j (fst i a))
      triangle = S.elim (λ _ → S.isSetPathImplicit) λ u →
        cong S.∣_∣₂ (bot□ {A = S₊∙ 4} 13 u)
        ∙ cong (fst A.up) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

    module At (r : ℕ) where
      module R = Quotient.At.Read r (π'-comm 17 {A = S₊∙ 9}) read

      abstract
        bound : {k l : ℕ} → ImageBound k (times-four (suc (pow2 r))) →
          ImageBound l (times-five (pow2 r)) → ImageBound (2 * (k * l)) (fst to-nine)
        bound lo hi = precompose-surjection (fst to-nine) (fst A.up)
          (λ x → T.∣ Iso.inv (fst A.adj) x , Iso.sec (fst A.adj) x ∣₁)
          (extension-from-lift output (F.A→B 13) (fst j) two (F.Ker-A→B⊂Im-fib→A 13)
            (R.bound (image-via R.lower (times-four (suc (pow2 r)))
              (λ a → T.∣ a , cong (pos (suc (pow2 r)) ℤ[ E.A 9 ]·_)
                (cong (fst to-nine) (triangle a)) ∣₁) lo)
              (image-precompose (times-five (pow2 r)) (λ x → fst A.up (fst j x)) hi)))

  open At public using (bound)

abstract
  descend : (r : ℕ) {k l : ℕ} → ImageBound k (times-four (suc (pow2 r))) →
    ImageBound l (times-five (pow2 r)) → ImageBound (2 * (k * l)) (fst Tenth.double)
  descend r {k} {l} lo hi = transport (sym (image (2 * (k * l))))
    (T.rec (isPropImageBound (2 * (k * l)) (fst to-nine)) (λ { (h , p) → With.bound h p r {k} {l} lo hi }) FiveJames.extension)

  twenty-four : ImageBound 4 (times-four 9) → ImageBound 3 (times-five 8) →
    ImageBound 24 (fst Tenth.double)
  twenty-four = descend 3 {4} {3}

-- Eliminate the C₁₂₀ axis in the quaternionic splitting up to two
-- cosets, after any chosen multiple of the fourfold suspension.
abstract
  quaternionic : (n k : ℕ) → ImageBound k (times-three n) → ImageBound (2 * k) (times-four n)
  quaternionic n = Q.Read.bound
    (compGroupHom to-nine (Torsion.scale (E.A 9) (π'-comm 17 {A = S₊∙ 9}) n))

  from-three : ImageBound 2 (times-three 9) → ImageBound 3 (times-five 8) →
    ImageBound 24 (fst Tenth.double)
  from-three lo = twenty-four (quaternionic 9 2 lo)
