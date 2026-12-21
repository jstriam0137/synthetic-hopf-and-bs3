{-# OPTIONS --safe --cubical --guardedness #-}
module ShuffleCone where

-- The shuffle loop factors through the actual cofiber. The south
-- pole moves along the basepoint path of f while north stays fixed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.HITs.Susp.Base using (Susp; Susp∙; north; south; merid)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.Data.Unit using (tt)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; cofiber-extension∙)

module For {B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C) (p : f ∘∙ g ≡ const∙ _ _) where
  Z = Σ[ b ∈ typ B ] fst g b ≡ pt C

  j : Susp∙ Z →∙ PointedArrow.Cofiber g
  fst j north = inl tt
  fst j south = inr (pt C)
  fst j (merid (b , q) i) = (push b ∙ cong inr q) i
  snd j = refl

  u : PointedArrow.Cofiber g →∙ D
  u = cofiber-extension∙ (fst g) (pt D) (fst f) (λ b → sym (λ t → fst (p t) b))

  n : Susp∙ Z →∙ D
  fst n north = pt D
  fst n south = pt D
  fst n (merid (b , q) i) = (sym (λ t → fst (p t) b) ∙ cong (fst f) q ∙ snd f) i
  snd n = refl

  private
    move : I → Susp Z → typ D
    move t north = pt D
    move t south = snd f t
    move t (merid (b , q) i) =
      (sym (λ s → fst (p s) b) ∙ compPath-filler (cong (fst f) q) (snd f) t) i

    start : (w : Susp Z) → fst n w ≡ move i1 w
    start north = refl
    start south = refl
    start (merid (b , q) i) = refl

    compare : (w : Susp Z) → move i0 w ≡ fst u (fst j w)
    compare north = refl
    compare south = refl
    compare (merid (b , q) i) t = cong-∙ (fst u) (push b) (cong inr q) (~ t) i

  factor : n ≡ u ∘∙ j
  factor = (λ t → funExt start t , refl) ∙ (λ t → move (~ t) , refl)
    ∙ (λ t → funExt compare t , rUnit (refl {x = pt D}) t)
