{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.NaturalTotalConeFields where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Sigma using (Σ-syntax; ΣPathP)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCounitNaturality as Cone
import HopfInvariantOne.Geometry.PointedPushout as Push
import HopfInvariantOne.Geometry.SmashTotalConeData as Total

module At {ℓ : Level} {A B C D : Pointed ℓ}
  (f : A →∙ B) (g : A →∙ C) (u : B →∙ D) (v : C →∙ D) (s : u ∘∙ f ≡ v ∘∙ g) where
  module S = Total.SquareData f g u v s
  P = Push.PointedPushout f g
  module For (Z : Pointed ℓ) where
    Data = Σ[ m ∈ (typ D → typ Z) ]
           Σ[ l ∈ ((b : typ B) → pt Z ≡ m (u .fst b)) ]
           Σ[ r ∈ ((c : typ C) → pt Z ≡ m (v .fst c)) ]
           ((a : typ A) → PathP (λ i → pt Z ≡ m (s i .fst a)) (l (f .fst a)) (r (g .fst a)))
    cap : (d : Data) (x : typ P) → pt Z ≡ d .fst (S.attachment .fst x)
    cap (m , l , r , k) (inl b) = l b
    cap (m , l , r , k) (inr c) = r c
    cap (m , l , r , k) (push a i) = k a i
    unfold : Iso Data (Cof.ConeData (S.attachment .fst) Z)
    Iso.fun unfold d = d .fst , cap d
    Iso.inv unfold (m , h) = m , (λ b → h (inl b)) , (λ c → h (inr c)) , (λ a i → h (push a i))
    Iso.ret unfold _ = refl
    Iso.sec unfold (m , h) = ΣPathP (refl , funExt λ { (inl b) → refl ; (inr c) → refl ; (push a i) → refl })
    mapping : Iso Data (S.Q →∙ Z)
    mapping = compIso unfold (Cof.cofiberMappingIso (S.attachment .fst) Z)
    pointed-fields : Iso Data (S.At.Data Z)
    pointed-fields = compIso mapping (invIso (S.At.mapping Z))

  module Post {Z W : Pointed ℓ} (h : Z →∙ W) where
    module X = For Z
    module Y = For W
    private
      act : {z : typ Z} → pt Z ≡ z → pt W ≡ h .fst z
      act p = sym (h .snd) ∙ cong (h .fst) p
    fields : X.Data → Y.Data
    fields (m , l , r , k) = (λ d → h .fst (m d)) , (λ b → act (l b)) ,
      (λ c → act (r c)) , (λ a i → act (k a i))
    cap-natural : (d : X.Data) (x : typ P) → Y.cap (fields d) x ≡ act (X.cap d x)
    cap-natural d (inl _) = refl
    cap-natural d (inr _) = refl
    cap-natural d (push _ _) = refl
    extend : (d : X.Data) → h ∘∙ Iso.fun X.mapping d ≡ Iso.fun Y.mapping (fields d)
    extend d = sym (Cof.cofiber-mapping-sec (S.attachment .fst) W composed)
      ∙ cong (Cof.cone-to-map (S.attachment .fst) W)
        (ΣPathP (refl , funExt (λ x → cong (λ p → sym p ∙ cong (h .fst) (X.cap d x)) (sym (lUnit (h .snd))) ∙ sym (cap-natural d x))))
      where composed = h ∘∙ Iso.fun X.mapping d
    read : (t : S.Q →∙ Z) → Iso.inv Y.mapping (h ∘∙ t) ≡ fields (Iso.inv X.mapping t)
    read t = cong (Iso.inv Y.mapping) (cong (h ∘∙_) (sym (Iso.sec X.mapping t)) ∙ extend (Iso.inv X.mapping t)) ∙ Iso.ret Y.mapping _
