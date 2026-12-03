{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarFaceHom where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_)
import Cubical.Data.Vec.Base as V
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import HopfInvariantOne.Algebra.ColoredCobarNormalizedMap using (Slot; unit; pos)
import HopfInvariantOne.Algebra.ColoredCobarIndexedFaces as Indexed

module At (A : Type₀) (combine : A → A → List A) (G : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (G .snd) x x ≡ AbGroupStr.0g (G .snd)) where
  module I = Indexed.At A ℕ combine G twice
  module D = I.D
  open AbGroupStr (G .snd) using (0g; _+_; +IdL; +Assoc; +Comm)
  T : ℕ → AbGroup ℓ-zero
  T r = ΠAbGroup {X = V.Vec (Slot A) r} (λ _ → G)
  private
    shuffle : ∀ w x y z → (w + x) + (y + z) ≡ (w + y) + (x + z)
    shuffle w x y z = sym (+Assoc w x (y + z)) ∙ cong (w +_) (+Assoc x y z ∙ cong (_+ z) (+Comm x y) ∙ sym (+Assoc y x z)) ∙ +Assoc w y (x + z)
    sum-add : ∀ f g xs → D.total (λ a → f a + g a) xs ≡ D.total f xs + D.total g xs
    sum-add f g [] = sym (+IdL 0g)
    sum-add f g (a ∷ xs) = cong ((f a + g a) +_) (sum-add f g xs) ∙ shuffle _ _ _ _
    end-add : ∀ u x y → D.endpoint u (x + y) ≡ D.endpoint u x + D.endpoint u y
    end-add unit x y = refl
    end-add (pos a) x y = sym (+IdL 0g)
    product-add : ∀ u v f g → D.product u v (λ z → f z + g z) ≡ D.product u v f + D.product u v g
    product-add unit v f g = refl
    product-add (pos a) unit f g = refl
    product-add (pos a) (pos b) f g = sum-add (λ z → f (pos z)) (λ z → g (pos z)) (combine a b)
    after-add : ∀ {s} (i : F.Fin (suc s)) f g u vs
      → I.after-first i (λ ts → f ts + g ts) u vs ≡ I.after-first i f u vs + I.after-first i g u vs
    after-add {zero} F.zero f g u V.[] = end-add u (f V.[]) (g V.[])
    after-add {suc s} F.zero f g u (v V.∷ vs) = product-add u v (λ z → f (z V.∷ vs)) (λ z → g (z V.∷ vs))
    after-add {suc s} (F.suc i) f g u (v V.∷ vs) = after-add i (λ ts → f (u V.∷ ts)) (λ ts → g (u V.∷ ts)) v vs
    face-add : ∀ {s} (i : F.Fin (suc (suc s))) f g vs
      → I.face i (λ ts → f ts + g ts) vs ≡ I.face i f vs + I.face i g vs
    face-add F.zero f g (u V.∷ vs) = end-add u (f vs) (g vs)
    face-add (F.suc i) f g (u V.∷ vs) = after-add i f g u vs
  face : ∀ {s} → F.Fin (suc (suc s)) → AbGroupHom (T s) (T (suc s))
  face i .fst = I.face i
  face i .snd = makeIsGroupHom (λ f g → funExt (face-add i f g))
