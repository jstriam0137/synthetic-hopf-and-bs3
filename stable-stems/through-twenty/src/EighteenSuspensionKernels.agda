{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenSuspensionKernels where

-- Stabilization on the eighteenth diagonal. Any lift of the
-- Whitehead square gives a generator of the indicated kernel.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import ChosenCharts using (C)
open import EighteenUpperColumns
open import EighteenMooreBoundary using (module Q₁₇)
open import EighteenDoubleKernel using (module Q₁₈; next-live; live)
open import EighteenWhiteheadLift using (double; fourth)
import EighteenUpperParity as P
import CompositeKernel
import CyclicDyadic
import DyadicCyclicChart

private
  label : Fin 2 → fst A₁₉
  label i = fst (fst P.chart) (i , 1π' 38)

  abstract
    cases : (x : fst A₁₉) → isInKer E₁₉ x → T.∥ (x ≡ 1π' 37) ⊎ (x ≡ w) ∥₁
    cases x t = T.∣ ℤ/2-elim {A = λ i → (x ≡ label i) → (x ≡ 1π' 37) ⊎ (x ≡ w)}
      (λ a → inl (a ∙ IsGroupHom.pres1 (snd P.chart)))
      (λ a → inr (a ∙ P.square)) i
      (sym p ∙ cong (λ z → fst (fst P.chart) (i , z)) (sym (P.suspends i y) ∙ cong (fst E₁₉) p ∙ t)) ∣₁
      where
      i : Fin 2
      i = fst (invEq (fst P.chart) x)
      y : fst P.Stable
      y = snd (invEq (fst P.chart) x)
      p : fst (fst P.chart) (i , y) ≡ x
      p = secEq (fst P.chart) x

  module A = CompositeKernel.Line E₁₇ Q₁₇.w Q₁₇.killed Q₁₇.possible
  module B = CompositeKernel.Line E₁₈ Q₁₈.w Q₁₈.killed Q₁₈.possible
  module D = CompositeKernel.Line E₁₉ w Nineteen.square-suspends-to-zero cases
  module F = CompositeKernel.Four E₁₈ E₁₉ B.bound D.bound Q₁₈.w Q₁₈.period next-live
  module M = CompositeKernel.Along E₁₈ E₁₉
  module L = CompositeKernel.Along E₁₇ M.h

stabilize₁₈ = M.h
stabilize₁₇ = L.h

module At₁₈ (x : fst A₁₈) (p : fst E₁₈ x ≡ w) where
  private module W = F.With x (cong (fst E₁₉) p ∙ Nineteen.square-suspends-to-zero) (double x p)
  open W public using (chart; first)

module At₁₇ (x : fst A₁₇) (p : fst from-seventeen x ≡ w) where
  private
    d = sym (CyclicDyadic.Powers.read A₁₇ 2 x) ∙ fourth x p
    module R = DyadicCyclicChart.Along.Given 2 6 refl {L.K}
      (L.bound {2} {4} A.bound (M.bound {2} {2} B.bound D.bound))
      (x , cong (fst E₁₉) p ∙ Nineteen.square-suspends-to-zero)
      (kerGroup≡ L.h (cong (λ y → GroupStr._·_ (snd A₁₇) y y) d
        ∙ sym (CyclicDyadic.Powers.read A₁₇ 1 Q₁₇.w) ∙ Q₁₇.period))
      (λ r → live (sym d ∙ cong fst r))

  chart : GroupEquiv (C 8) (kerGroup stabilize₁₇)
  chart = R.chart

  abstract
    first : fst (fst (fst chart) fone) ≡ x
    first = cong fst R.first

abstract
  kernel₁₈ : T.∥ GroupEquiv (C 4) (kerGroup stabilize₁₈) ∥₁
  kernel₁₈ = T.map (λ { (x , p) → At₁₈.chart x p }) (eighteen w)

  kernel₁₇ : T.∥ GroupEquiv (C 8) (kerGroup stabilize₁₇) ∥₁
  kernel₁₇ = T.map (λ { (x , p) → At₁₇.chart x p }) (upper w)
