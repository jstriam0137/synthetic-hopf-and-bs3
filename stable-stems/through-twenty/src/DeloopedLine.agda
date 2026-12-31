{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DeloopedLine where

-- For a delooping of X, the adjoint S X → B has fibre X ∗ X.
-- This is the first Ganea fibration, expressed without choosing
-- a multiplication on X or identifying orientations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; invEq; secEq; retEq; equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
open import Cubical.Foundations.Transport using (substInPathsL)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_; ΣUnit; Σ-cong-equiv-fst)
open import Cubical.HITs.Susp using (north; south; merid; Susp; Susp∙; suspFun; ΩSuspAdjointIso)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Join as J
open import Cubical.Homotopy.Loopspace using (Ω)

module At {ℓ : Level} {X : Type₀} (B : Pointed ℓ) (e : X ≃ typ (Ω B)) where
  j : Susp X → typ B
  j north = pt B
  j south = pt B
  j (merid x i) = fst e x i

  D : Susp X → Type ℓ
  D x = pt B ≡ j x

  private
    Y = typ (Ω B)
    Z = D ∘ fst (P.PushoutSusp≃Susp {A = X})
    L = P.PushoutΣL (λ _ → tt) (λ _ → tt) Z
    R = P.PushoutΣR (λ _ → tt) (λ _ → tt) Z
    act : (y : Y) → X ≃ Y
    act y = compEquiv e (compPathlEquiv y)
    middle : (X × Y) ≃ (Y × Y)
    middle = isoToEquiv (iso (λ { (x , y) → y , fst (act y) x })
      (λ { (y , z) → invEq (act y) z , y })
      (λ { (y , z) i → y , secEq (act y) z i })
      (λ { (x , y) i → retEq (act y) x i , y }))

    vertices : P.Pushout L R ≃ J.join Y Y
    vertices = compEquiv (P.pushoutEquiv L R fst snd middle (ΣUnit (Z ∘ P.inl)) (ΣUnit (Z ∘ P.inr))
      refl (funExt λ { (x , y) → substInPathsL (fst e x) y })) (J.joinPushout≃join Y Y)

  abstract
    fibre : Σ (Susp X) D ≃ J.join X X
    fibre = compEquiv (invEquiv (Σ-cong-equiv-fst {B = D} P.PushoutSusp≃Susp))
      (compEquiv (P.ΣPushout≃PushoutΣ (λ _ → tt) (λ _ → tt) Z)
        (compEquiv vertices (invEquiv (isoToEquiv (J.Iso→joinIso (equivToIso e) (equivToIso e))))))

    factor : (A : Pointed₀) (h : Susp∙ (typ A) →∙ B) →
      Σ[ g ∈ (typ A → X) ] ((g (pt A) ≡ invEq e refl) × (j ∘ suspFun g ≡ fst h))
    factor A h = invEq e ∘ fst a , cong (invEq e) (snd a) ,
      funExt p ∙ cong fst (Iso.sec (ΩSuspAdjointIso {A = A} {B = B}) h)
      where
      a : A →∙ Ω B
      a = Iso.inv (ΩSuspAdjointIso {A = A} {B = B}) h
      p : (x : Susp (typ A)) → j (suspFun (invEq e ∘ fst a) x) ≡
          fst (Iso.fun (ΩSuspAdjointIso {A = A} {B = B}) a) x
      p north = refl
      p south = refl
      p (merid x i) k = secEq e (fst a x) k i
