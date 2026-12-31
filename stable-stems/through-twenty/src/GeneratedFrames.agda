{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module GeneratedFrames where

-- Finite spans in an arbitrary abelian group. Using the image group
-- allows relations among the generators, without an equality test.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.AbGroup.Instances.DirectProduct using (AbDirProd)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
open import Cubical.Algebra.Group.Subgroup using (imGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; distrℤ·)
open import Cubical.Algebra.Group.MorphismProperties using
  (trivGroupHom; idGroupHom; makeIsGroupHom; compGroupHom; GroupHom≡)
open IsGroupHom

-- Free n has n + 1 generators. A zero homomorphism represents
-- the zero span, so we never need a separate empty-tuple case.
Free : ℕ → AbGroup ℓ-zero
Free zero = ℤAbGroup
Free (suc n) = AbDirProd ℤAbGroup (Free n)

Generated : AbGroup ℓ-zero → Type₀
Generated V = T.∥ Σ[ n ∈ ℕ ] Σ[ f ∈ AbGroupHom (Free n) V ] isSurjective f ∥₁

module In (V : AbGroup ℓ-zero) where
  private module G = AbGroupStr (snd V)

  record Frame : Type₁ where
    constructor frame
    field
      index : ℕ
      span : AbGroupHom (Free index) V
  open Frame public

  space : Frame → AbGroup ℓ-zero
  space i = Group→AbGroup (imGroup (span i)) λ x y →
    Σ≡Prop (λ _ → T.squash₁) (G.+Comm (fst x) (fst y))

  read : (i : Frame) → AbGroupHom (space i) V
  read i = fst , makeIsGroupHom (λ _ _ → refl)

  initial = frame 0 trivGroupHom
  Arrow : Frame → Frame → Type₀
  Arrow i j = Σ[ h ∈ AbGroupHom (space i) (space j) ] compGroupHom h (read j) ≡ read i

  adjoin : (i : Frame) (v : fst V) →
    Σ[ j ∈ Frame ] Arrow i j × (Σ[ x ∈ fst (space j) ] fst (read j) x ≡ v)
  adjoin (frame n f) v = j , (incl , GroupHom≡ refl) ,
    (v , T.∣ (pos 1 , z) , one ∣₁) , refl
    where
    line : AbGroupHom ℤAbGroup V
    line = (λ k → k ℤ[ AbGroup→Group V ]· v) ,
      makeIsGroupHom (distrℤ· (AbGroup→Group V) v)
    next : AbGroupHom (Free (suc n)) V
    next = addGroupHom (Free (suc n)) V
      (compGroupHom (fst , makeIsGroupHom (λ _ _ → refl)) line)
      (compGroupHom (snd , makeIsGroupHom (λ _ _ → refl)) f)
    j = frame (suc n) next
    z = AbGroupStr.0g (snd (Free n))
    one : fst next (pos 1 , z) ≡ v
    one = cong₂ G._+_ (G.+IdR v) (pres1 (snd f)) ∙ G.+IdR v
    incl : AbGroupHom (space (frame n f)) (space j)
    fst incl (x , p) = x , T.map (λ { (t , q) → (pos 0 , t) , G.+IdL _ ∙ q }) p
    snd incl = makeIsGroupHom (λ _ _ → Σ≡Prop (λ _ → T.squash₁) refl)

  clear : (i : Frame) (x : fst (space i)) → fst (read i) x ≡ G.0g →
    Σ[ h ∈ AbGroupHom (space i) (space i) ] (compGroupHom h (read i) ≡ read i) ×
      (fst h x ≡ AbGroupStr.0g (snd (space i)))
  clear i x p = idGroupHom , GroupHom≡ refl , Σ≡Prop (λ _ → T.squash₁) p

  complete : (i : Frame) → isSurjective (read i) → Generated V
  complete i e = T.∣ index i , span i , (λ x → T.rec T.squash₁
    (λ { (v , p) → subst (Cubical.Algebra.Group.Morphisms.isInIm (span i)) p (snd v) }) (e x)) ∣₁
