{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.LoopedCofiberAugmentation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomHom∙; coHomFun∙)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
import HopfInvariantOne.Geometry.CofiberCounit as Cone
import HopfInvariantOne.Geometry.CofiberQuotientNaturality as Ord
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Coh
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L
import HopfInvariantOne.Geometry.IteratedCounitCohomologyNaturality as N
import HopfInvariantOne.Geometry.IteratedCofiberCounitQuotient as Q
import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap as Map

module At {A B U V : Pointed₀} (f : A →∙ B) (g : U →∙ V) (r : ℕ)
  (a : A →∙ (Ω^ r) U) (b : B →∙ (Ω^ r) V) (e : Ω^→ r g ∘∙ a ≡ b ∘∙ f) where
  private
    module F = Cone.PointedArrow f using (quotient; Cofiber)
    module G = Cone.PointedArrow g using (quotient; Cofiber)
    module R = Cone.PointedArrow (L.loopArrow r g) using (quotient)
    module M = Map.Square f g r a b e using (suspended; on-cofiber; into-coherent; pull)
    module T = Map.Target g r using (back; back-quotient; codomain-back)
    module C = Ord.Construction f (Ω^→ r g) a b (sym e) using (quotient-square)
    beta = T.codomain-back ∘∙ b
    s : {P Q : Pointed₀} → (P →∙ Q) → L.suspendObject r P →∙ L.suspendObject r Q
    s = L.suspendArrow r
    w = L.omega r g
    coherent : M.into-coherent ∘∙ F.quotient ≡ R.quotient ∘∙ beta
    coherent = ∘∙-assoc T.back M.on-cofiber F.quotient
      ∙ cong (T.back ∘∙_) C.quotient-square
      ∙ sym (∘∙-assoc T.back (Cone.PointedArrow.quotient (Ω^→ r g)) b)
      ∙ cong (_∘∙ b) T.back-quotient ∙ ∘∙-assoc R.quotient T.codomain-back b
  codomain : L.suspendObject r B →∙ V
  codomain = L.iterated-counit r V ∘∙ s beta
  abstract
    quotient-square : M.suspended ∘∙ s F.quotient ≡ G.quotient ∘∙ codomain
    quotient-square = ∘∙-assoc w (s M.into-coherent) (s F.quotient)
      ∙ cong (w ∘∙_) (sym (N.suspend-comp r M.into-coherent F.quotient) ∙ cong s coherent ∙ N.suspend-comp r R.quotient beta)
      ∙ sym (∘∙-assoc w (s R.quotient) (s beta))
      ∙ cong (_∘∙ s beta) (Q.At.quotient-square g r) ∙ ∘∙-assoc G.quotient (L.iterated-counit r V) (s beta)
  base-map : (d : ℕ) → AbGroupHom (coHomRedGr (r + d) ℤ/2 V) (coHomRedGr d ℤ/2 B)
  base-map d = compGroupHom (coHomHom∙ (r + d) codomain) (Map.desuspend r d B)
  abstract
    augmented : (d : ℕ) (u : coHomRed (r + d) ℤ/2 G.Cofiber) →
      coHomFun∙ d F.quotient (M.pull d .fst u) ≡ base-map d .fst (coHomFun∙ (r + d) G.quotient u)
    augmented d u = N.down-natural r d F.quotient (coHomFun∙ (r + d) M.suspended u)
      ∙ cong (Map.desuspend r d B .fst) (Coh.Functor.compose ℤ/2 (r + d) (s F.quotient) M.suspended u
        ∙ cong (λ h → coHomFun∙ (r + d) h u) quotient-square
        ∙ sym (Coh.Functor.compose ℤ/2 (r + d) codomain G.quotient u))
