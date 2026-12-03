{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.IteratedSuspensionOrder where

-- The connecting map of the finite loop comparison commutes with the
-- actual iterated counit after an explicit, natural reordering of its
-- suspension coordinates. No identification of the reordering with a
-- cohomological sign is needed for or asserted by this statement.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.HITs.Susp.Base using (Susp∙; suspFun; suspFun∙; north; south; merid)
open import Cubical.HITs.Susp.Properties using (suspFunComp)
open import Cubical.Homotopy.Loopspace using (Ω)
import HopfInvariantOne.Geometry.CofiberCounit as C
import HopfInvariantOne.Geometry.IteratedCofiberCounit as It
import HopfInvariantOne.Geometry.IteratedCounitConnecting as F
import HopfInvariantOne.Geometry.ConnectingSuspensionOrder as O
import HopfInvariantOne.Geometry.SuspensionOrderNaturality as N

private
  variable ℓ : Level
  S : Pointed ℓ → Pointed ℓ
  S X = Susp∙ (typ X)
  u : ∀ {X Y : Pointed ℓ} → X →∙ Y → S X →∙ S Y
  u f = suspFun∙ (f .fst)
  scomp : ∀ {X Y Z : Pointed ℓ} (f : Y →∙ Z) (g : X →∙ Y) → u (f ∘∙ g) ≡ u f ∘∙ u g
  scomp f g = ΣPathP (suspFunComp (f .fst) (g .fst) , rUnit refl)

order : (r : ℕ) (X : Pointed ℓ) → It.suspendObject r (S X) →∙ S (It.suspendObject r X)
order zero X = idfun∙ _
order (suc r) X = O.Order.change (It.suspendObject r X) ∘∙ u (order r X)

factor : (r : ℕ) (A : Pointed ℓ)
  → F.factor r A ≡ u (It.iterated-counit r A) ∘∙ order r (It.loopObject r A)
factor zero A = (ΣPathP ((funExt λ { north → refl ; south → refl ; (merid x i) → refl }) , refl))
  ∙ sym (∘∙-idˡ (u (idfun∙ A)))
factor (suc r) A =
  cong₂ _∘∙_ (sym (O.Factor.comparison A)) (cong u (factor r (Ω A)))
  ∙ ∘∙-assoc e' v (u (h' ∘∙ w))
  ∙ cong (λ k → e' ∘∙ (v ∘∙ k)) (scomp h' w)
  ∙ cong (e' ∘∙_) (sym (∘∙-assoc v (u h') (u w)))
  ∙ cong (λ k → e' ∘∙ (k ∘∙ u w)) (sym (N.natural h))
  ∙ cong (e' ∘∙_) (∘∙-assoc (u h') vs (u w))
  ∙ sym (∘∙-assoc e' (u h') (vs ∘∙ u w))
  ∙ cong (_∘∙ (vs ∘∙ u w)) (sym (scomp e h'))
  where
  X = It.loopObject r (Ω A)
  e = C.counit A
  e' = u e
  h = It.iterated-counit r (Ω A)
  h' = u h
  w = order r X
  v = O.Order.change (Ω A)
  vs = O.Order.change (It.suspendObject r X)

square : ∀ {A B : Pointed ℓ} (r : ℕ) (f : A →∙ B) →
  C.connecting∙ (f .fst) ∘∙ It.omega r f
  ≡ (u (It.iterated-counit r A) ∘∙ order r (It.loopObject r A))
    ∘∙ It.suspendArrow r (C.connecting∙ (It.loopArrow r f .fst))
square {A = A} r f = F.square r f ∙ cong (_∘∙ It.suspendArrow r (C.connecting∙ (It.loopArrow r f .fst))) (factor r A)
