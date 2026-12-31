{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphereOverlap where

-- Reduced loop-valued maps commute pointwise if they share a
-- suspension variable. The two maps need not share any others.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; cong₂Funct)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed using (Pointed₀; typ; _→∙_)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; ΩSuspAdjointIso; toΩ→fromSusp)

module For {X : Type₀} (x : X) where
  private
    L = x ≡ x
    e : L
    e = refl
    Loop : Pointed₀
    Loop = L , e

    interchange : (p : e ≡ e) → cong (_∙ e) p ≡ cong (e ∙_) p
    interchange p = sym (fromPathP {A = λ i → rUnit e i ≡ rUnit e i}
      {x = p} {y = cong (_∙ e) p} (λ i j → rUnit (p j) i)) ∙
      fromPathP {A = λ i → rUnit e i ≡ rUnit e i}
        {x = p} {y = cong (e ∙_) p} (λ i j → lUnit (p j) i)

    swap : (p q : e ≡ e) → cong₂ _∙_ p q ≡ cong₂ _∙_ q p
    swap p q = cong₂Funct _∙_ p q
      ∙ cong₂ _∙_ (interchange p) (sym (interchange q))
      ∙ sym (cong₂Funct (λ a b → b ∙ a) p q)

    share : (A : Pointed₀) (f g : A →∙ Ω Loop) (t : Susp (typ A)) →
      fst (toΩ→fromSusp f) t ∙ fst (toΩ→fromSusp g) t ≡ fst (toΩ→fromSusp g) t ∙ fst (toΩ→fromSusp f) t
    share A f g north = refl
    share A f g south = refl
    share A f g (merid a i) j = swap (fst f a) (fst g a) j i

  abstract
    commute : (A : Pointed₀) (f g : Susp (typ A) → L) → f north ≡ e → g north ≡ e →
      (t : Susp (typ A)) → f t ∙ g t ≡ g t ∙ f t
    commute A f g p q t = cong₂ _∙_ (sym (at (f , p))) (sym (at (g , q)))
      ∙ share A (Iso.inv adj (f , p)) (Iso.inv adj (g , q)) t
      ∙ cong₂ _∙_ (at (g , q)) (at (f , p))
      where
      adj : Iso (A →∙ Ω Loop) (Susp∙ (typ A) →∙ Loop)
      adj = ΩSuspAdjointIso
      at : (h : Susp∙ (typ A) →∙ Loop) → fst (Iso.fun adj (Iso.inv adj h)) t ≡ fst h t
      at h = cong (λ k → fst k t) (Iso.sec adj h)
