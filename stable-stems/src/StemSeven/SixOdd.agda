{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SixOdd where

-- On every odd torsion subgroup, suspension from S³ is injective
-- into both S⁷ and S⁹. For the surjective direction, six-zero
-- suffices at 5 and the two-coset bound suffices for all odd orders.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone; flast)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (Labels)
open import StemSeven.Projection using (D₇; G; Projection; SphereFibre)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.FromThree using (S)
open import StemSeven.OddKernel using (Source)
open import StemSeven.SixKernel using (E; four; Residual)
open import StemSeven.SixCosets using (six-zero)
import StemSeven.SixKernel as K
import StemSeven.JamesDescent as D
import StemSeven.JamesResidual as R
import StemSeven.TorsionTransfer as TT

private
  module U = GroupStr (snd Source)
  module V = GroupStr (snd R.C.Q)
  open IsGroupHom

abstract
  two-zero : R.TwoCosets → Residual 2
  two-zero bounded u = cong (x V.·_) (V.·IdR x)
    ∙ PT.rec (V.is-set _ _) decide (bounded 3 family)
    where
    x : fst R.C.Q
    x = fst R.residual u
    family : Fin 3 → fst Source
    family (0 , _) = U.1g
    family (1 , _) = u
    family (2 , _) = u U.· u
    family (suc (suc (suc _)) , p) = Empty.rec p

    trivial : x ≡ V.1g → x V.· x ≡ V.1g
    trivial p = cong (x V.·_) p ∙ V.·IdR x ∙ p

    decide : Labels 2 (λ i → fst R.residual (family i)) → x V.· x ≡ V.1g
    decide (l , f) = cases (D.Tiny.repeated (l fzero) (l fone) (l flast))
      where
      open import Cubical.Data.Sum.Base using (_⊎_)
      cases : (l fzero ≡ l fone) ⊎ ((l fone ≡ l flast) ⊎ (l fzero ≡ l flast))
        → x V.· x ≡ V.1g
      cases (inl p) = trivial (f fone fzero (sym p) ∙ pres1 (snd R.residual))
      cases (inr (inl p)) = trivial (GroupTheory.·CancelL R.C.Q x
        (sym (pres· (snd R.residual) u u) ∙ f flast fone (sym p) ∙ sym (V.·IdR x)))
      cases (inr (inr p)) = sym (pres· (snd R.residual) u u)
        ∙ f flast fzero (sym p) ∙ pres1 (snd R.residual)

module Low = TT.Torsion S (π'-comm 8 {A = S₊∙ 3})
module Mid = TT.Torsion D₇ (π'-comm 12 {A = S₊∙ 7})
module High = TT.Torsion G (π'-comm 14 {A = S₊∙ 9})
module Four = TT.At (π'-comm 8) (π'-comm 12) four
module Six = TT.At (π'-comm 8) (π'-comm 14) E

module Lower (q : Map) (s : Chart q) (e : isContr (π' 11 (S₊∙ 7))) where
  private
    module L = K.Lower q s e

  injective : (r : ℕ) → isInjective (Four.restriction (suc (2 · r)))
  injective r = Four.Kernel.injective _ 8 (TT.eight r) L.kernel

  away : (p : ℕ) → TT.Inverse p 8 → TT.Inverse p 24 →
    GroupEquiv (Low.group p) (Mid.group p)
  away p ki mi = Four.Kernel.Cover.equivalence p 8 ki L.kernel 24 mi (L.multiples 6 six-zero)

  five : GroupEquiv (Low.group 5) (Mid.group 5)
  five = away 5 (TT.eight 2) (TT.inverse 5 24 4 19 refl)

  odd : R.TwoCosets → (r : ℕ) →
    GroupEquiv (Low.group (suc (2 · r))) (Mid.group (suc (2 · r)))
  odd bound r = Four.Kernel.Cover.equivalence _ 8 (TT.eight r) L.kernel 8
    (TT.eight r) (L.multiples 2 (two-zero bound))

  computes-five : (x : fst (Low.group 5)) → fst (fst (fst five) x) ≡ fst four (fst x)
  computes-five x = refl

  computes : (bound : R.TwoCosets) (r : ℕ) (x : fst (Low.group (suc (2 · r)))) →
    fst (fst (fst (odd bound r)) x) ≡ fst four (fst x)
  computes bound r x = refl

module On (q : Map) (s : Chart q) (e : isContr (π' 11 (S₊∙ 7)))
  (h : Projection) (t : SphereFibre h) where
  private
    module L = K.On q s e h t

  injective : (r : ℕ) → isInjective (Six.restriction (suc (2 · r)))
  injective r = Six.Kernel.injective _ 8 (TT.eight r) L.kernel

  away : (p : ℕ) → TT.Inverse p 8 → TT.Inverse p 48 →
    GroupEquiv (Low.group p) (High.group p)
  away p ki mi = Six.Kernel.Cover.equivalence p 8 ki L.kernel 48 mi (L.descend six-zero)

  five : GroupEquiv (Low.group 5) (High.group 5)
  five = away 5 (TT.eight 2) (TT.inverse 5 48 2 19 refl)

  odd : R.TwoCosets → (r : ℕ) →
    GroupEquiv (Low.group (suc (2 · r))) (High.group (suc (2 · r)))
  odd bound r = Six.Kernel.Cover.equivalence _ 8 (TT.eight r) L.kernel 16
    (TT.sixteen r) (L.descend-two (two-zero bound))

  three : R.TwoCosets → GroupEquiv (Low.group 3) (High.group 3)
  three bound = odd bound 1

  fifteen : R.TwoCosets → GroupEquiv (Low.group 15) (High.group 15)
  fifteen bound = odd bound 7

  computes-five : (x : fst (Low.group 5)) → fst (fst (fst five) x) ≡ fst E (fst x)
  computes-five x = refl

  computes : (bound : R.TwoCosets) (r : ℕ) (x : fst (Low.group (suc (2 · r)))) →
    fst (fst (fst (odd bound r)) x) ≡ fst E (fst x)
  computes bound r x = refl
