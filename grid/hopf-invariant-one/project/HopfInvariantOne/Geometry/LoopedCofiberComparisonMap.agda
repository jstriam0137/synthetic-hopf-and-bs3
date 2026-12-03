{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.LoopedCofiberComparisonMap where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun∙; north; south; merid)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomHom∙)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^_; Ω^→)
open import Cubical.HITs.Pushout.Base using (cofib∙)
import HopfInvariantOne.Geometry.CofiberCounit as Cone
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as Coh
import HopfInvariantOne.Geometry.IteratedCofiberCounit as Loop

-- The coherent iterated counit peels the first loop, whereas actual tower
-- morphisms use the library's outer-loop recursion. Compare the whole arrow.
private
  Arrow = Σ[ A ∈ Pointed₀ ] Σ[ B ∈ Pointed₀ ] A →∙ B
  first : Arrow → Arrow
  first (A , B , f) = Ω A , Ω B , Ω→ f
  inner outer : ℕ → Arrow → Arrow
  inner r (A , B , f) = Loop.loopObject r A , Loop.loopObject r B , Loop.loopArrow r f
  outer r (A , B , f) = (Ω^ r) A , (Ω^ r) B , Ω^→ r f
  move : (r : ℕ) (u : Arrow) → inner r (first u) ≡ first (inner r u)
  move zero u = refl
  move (suc r) u = move r (first u)
  same : (r : ℕ) (u : Arrow) → inner r u ≡ outer r u
  same zero u = refl
  same (suc r) u = move r u ∙ cong first (same r u)
  quotient : Arrow → Pointed₀
  quotient (A , B , f) = cofib∙ (f .fst)

-- Expose the whole-arrow alignment used by Target.back so fiber and cofiber
-- transports can refer to the same path.
module Alignment where
  Step = first
  inside = inner
  outside = outer
  commute = move
  compare = same

desuspend : (r d : ℕ) (X : Pointed₀) →
  AbGroupHom (coHomRedGr (r + d) ℤ/2 (Loop.suspendObject r X)) (coHomRedGr d ℤ/2 X)
desuspend zero d X = idGroupHom
desuspend (suc r) d X = compGroupHom (Coh.Suspension.down ℤ/2 (r + d) {A = Loop.suspendObject r X}) (desuspend r d X)

private
  codomain : Arrow → Pointed₀
  codomain (A , B , f) = B
  inclusion : (u : Arrow) → codomain u →∙ quotient u
  inclusion (A , B , f) = Cone.PointedArrow.quotient f
  return-map : (D : Arrow → Pointed₀) {u v : Arrow} (p : u ≡ v) → D v →∙ D u
  return-map D {u} p = subst (λ Z → Z →∙ D u) (cong D p) (idfun∙ (D u))
  inclusion-return : {u v : Arrow} (p : u ≡ v) → return-map quotient p ∘∙ inclusion v ≡ inclusion u ∘∙ return-map codomain p
  inclusion-return {u} = J (λ v p → return-map quotient p ∘∙ inclusion v ≡ inclusion u ∘∙ return-map codomain p)
    (cong (_∘∙ inclusion u) (transportRefl (idfun∙ (quotient u))) ∙ ∘∙-idʳ (inclusion u)
      ∙ sym (∘∙-idˡ (inclusion u)) ∙ cong (inclusion u ∘∙_) (sym (transportRefl (idfun∙ (codomain u)))))

  domain : Arrow → Pointed₀
  domain (A , B , f) = A
  S : Pointed₀ → Pointed₀
  S X = Susp∙ (typ X)
  susp-id : (X : Pointed₀) → suspFun∙ (idfun (typ X)) ≡ idfun∙ (S X)
  susp-id X i .fst north = north
  susp-id X i .fst south = south
  susp-id X i .fst (merid x j) = merid x j
  susp-id X i .snd = refl
  connecting : (u : Arrow) → quotient u →∙ S (domain u)
  connecting (A , B , f) = Cone.connecting∙ (f .fst)
  connecting-return : {u v : Arrow} (p : u ≡ v) → connecting u ∘∙ return-map quotient p ≡ suspFun∙ (return-map domain p .fst) ∘∙ connecting v
  connecting-return {u} = J (λ v p → connecting u ∘∙ return-map quotient p ≡ suspFun∙ (return-map domain p .fst) ∘∙ connecting v)
    (cong (connecting u ∘∙_) (transportRefl (idfun∙ (quotient u))) ∙ ∘∙-idˡ (connecting u)
      ∙ sym (∘∙-idʳ (connecting u)) ∙ cong (_∘∙ connecting u) (sym (susp-id (domain u))
        ∙ cong (λ h → suspFun∙ (h .fst)) (sym (transportRefl (idfun∙ (domain u))))))
  object-step : (r : ℕ) (X : Pointed₀) → Loop.loopObject r (Ω X) ≡ Ω (Loop.loopObject r X)
  object-step zero X = refl
  object-step (suc r) X = object-step r (Ω X)
  object-path : (r : ℕ) (X : Pointed₀) → Loop.loopObject r X ≡ (Ω^ r) X
  object-path zero X = refl
  object-path (suc r) X = object-step r X ∙ cong Ω (object-path r X)
  domain-step : (r : ℕ) (u : Arrow) → cong domain (move r u) ≡ object-step r (domain u)
  domain-step zero u = refl
  domain-step (suc r) u = domain-step r (first u)
  domain-path : (r : ℕ) (u : Arrow) → cong domain (same r u) ≡ object-path r (domain u)
  domain-path zero u = refl
  domain-path (suc r) u = cong-∙ domain (move r u) (cong first (same r u))
    ∙ cong₂ _∙_ (domain-step r u) (cong (cong Ω) (domain-path r u))
  codomain-step : (r : ℕ) (u : Arrow) → cong codomain (move r u) ≡ object-step r (codomain u)
  codomain-step zero u = refl
  codomain-step (suc r) u = codomain-step r (first u)
  codomain-path : (r : ℕ) (u : Arrow) → cong codomain (same r u) ≡ object-path r (codomain u)
  codomain-path zero u = refl
  codomain-path (suc r) u = cong-∙ codomain (move r u) (cong first (same r u))
    ∙ cong₂ _∙_ (codomain-step r u) (cong (cong Ω) (codomain-path r u))

object-back : (r : ℕ) (X : Pointed₀) → (Ω^ r) X →∙ Loop.loopObject r X
object-back r X = subst (λ Z → Z →∙ Loop.loopObject r X) (object-path r X) (idfun∙ _)

module Target {A B : Pointed₀} (q : A →∙ B) (r : ℕ) where
  private
    lifted : Arrow
    lifted = A , B , q
  back : cofib∙ (Ω^→ r q .fst) →∙ cofib∙ (Loop.loopArrow r q .fst)
  back = subst (λ Z → Z →∙ quotient (inner r lifted)) (cong quotient (same r lifted)) (idfun∙ _)

  codomain-back : (Ω^ r) B →∙ Loop.loopObject r B
  codomain-back = return-map codomain (same r lifted)
  back-quotient : back ∘∙ Cone.PointedArrow.quotient (Ω^→ r q) ≡ Cone.PointedArrow.quotient (Loop.loopArrow r q) ∘∙ codomain-back
  back-quotient = inclusion-return (same r lifted)

  domain-back : (Ω^ r) A →∙ Loop.loopObject r A
  domain-back = return-map domain (same r lifted)
  back-connecting : Cone.connecting∙ (Loop.loopArrow r q .fst) ∘∙ back ≡ suspFun∙ (domain-back .fst) ∘∙ Cone.connecting∙ (Ω^→ r q .fst)
  back-connecting = connecting-return (same r lifted)
  domain-agrees : domain-back ≡ object-back r A
  domain-agrees = cong (λ h → subst (λ Z → Z →∙ Loop.loopObject r A) h (idfun∙ _)) (domain-path r lifted)
  codomain-agrees : codomain-back ≡ object-back r B
  codomain-agrees = cong (λ h → subst (λ Z → Z →∙ Loop.loopObject r B) h (idfun∙ _)) (codomain-path r lifted)

module Square {A B A' B' : Pointed₀} (p : A →∙ B) (q : A' →∙ B') (r : ℕ)
  (a : A →∙ (Ω^ r) A') (b : B →∙ (Ω^ r) B') (square : Ω^→ r q ∘∙ a ≡ b ∘∙ p) where
  on-cofiber : cofib∙ (p .fst) →∙ cofib∙ (Ω^→ r q .fst)
  on-cofiber = Cone.cofiber-map∙ (p .fst) (Ω^→ r q .fst) (a .fst) (b .fst) (λ x i → square (~ i) .fst x)
  into-coherent : cofib∙ (p .fst) →∙ cofib∙ (Loop.loopArrow r q .fst)
  into-coherent = Target.back q r ∘∙ on-cofiber
  suspended : Loop.suspendObject r (cofib∙ (p .fst)) →∙ cofib∙ (q .fst)
  suspended = Loop.omega r q ∘∙ Loop.suspendArrow r into-coherent
  pull : (d : ℕ) → AbGroupHom (coHomRedGr (r + d) ℤ/2 (cofib∙ (q .fst))) (coHomRedGr d ℤ/2 (cofib∙ (p .fst)))
  pull d = compGroupHom (coHomHom∙ (r + d) suspended) (desuspend r d (cofib∙ (p .fst)))
