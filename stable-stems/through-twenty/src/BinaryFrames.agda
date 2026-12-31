{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryFrames where

-- Finite spans over F₂. The target need not admit decidable equality.
-- Each kernel element can be killed by a rank-one correction, and any
-- new coefficient can be adjoined by adding one coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Instances.DirectProduct using (AbDirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤ/2-rec)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (trivGroupHom; idGroupHom; makeIsGroupHom; compGroupHom; GroupHom≡)
open IsGroupHom

Two : AbGroup ℓ-zero → Type₀
Two V = let module G = AbGroupStr (snd V) in (x : fst V) → x G.+ x ≡ G.0g

-- In an abelian group of exponent two, a + b + c + d = 0 implies
-- that a = b if and only if c = d.
module ZeroSum (V : AbGroup ℓ-zero) (two : Two V) where
  private module A = AbGroupStr (snd V)

  abstract
    cancel : (x y : fst V) → x A.+ y ≡ A.0g → x ≡ y
    cancel x y p = sym (A.+IdR _) ∙ cong (x A.+_) (sym (two y))
      ∙ A.+Assoc _ _ _ ∙ cong (A._+ y) p ∙ A.+IdL _

    paired : (a b c d : fst V) → (a A.+ b) A.+ (c A.+ d) ≡ A.0g →
      ((a ≡ b) → c ≡ d) × ((c ≡ d) → a ≡ b)
    paired a b c d h =
      (λ p → cancel c d (sym same ∙ cong (A._+ b) p ∙ two b)) ,
      (λ q → cancel a b (same ∙ cong (A._+ d) q ∙ two d))
      where
      same : a A.+ b ≡ c A.+ d
      same = cancel (a A.+ b) (c A.+ d) h

cube : ℕ → AbGroup ℓ-zero
cube zero = ℤ/2
cube (suc n) = AbDirProd ℤ/2 (cube n)

module C (n : ℕ) = AbGroupStr (snd (cube n))

twice : (n : ℕ) → Two (cube n)
twice zero = ℤ/2-elim refl refl
twice (suc n) (x , y) i = twice zero x i , twice n y i

private
  module Line (V : AbGroup ℓ-zero) (two : Two V) (x : fst V) where
    module G = AbGroupStr (snd V)
    map : AbGroupHom ℤ/2 V
    fst map = ℤ/2-rec G.0g x
    snd map = makeIsGroupHom (ℤ/2-elim (ℤ/2-elim (sym (G.+IdL G.0g)) (sym (G.+IdL x)))
      (ℤ/2-elim (sym (G.+IdR x)) (sym (two x))))

  detect : (n : ℕ) (x : fst (cube n)) →
    (x ≡ C.0g n) ⊎ (Σ[ p ∈ AbGroupHom (cube n) ℤ/2 ] fst p x ≡ (1 , tt))
  detect zero = ℤ/2-elim (inl refl) (inr (idGroupHom , refl))
  detect (suc n) (a , x) = ℤ/2-elim
    {A = λ b → ((b , x) ≡ C.0g (suc n)) ⊎ (Σ[ p ∈ AbGroupHom (cube (suc n)) ℤ/2 ] fst p (b , x) ≡ (1 , tt))}
    at-zero (inr ((fst , makeIsGroupHom (λ _ _ → refl)) , refl)) a
    where
    at-zero : (((0 , tt) , x) ≡ C.0g (suc n)) ⊎
      (Σ[ p ∈ AbGroupHom (cube (suc n)) ℤ/2 ] fst p ((0 , tt) , x) ≡ (1 , tt))
    at-zero with detect n x
    ... | inl p = inl (λ t → (0 , tt) , p t)
    ... | inr (p , e) = inr (compGroupHom (snd , makeIsGroupHom (λ _ _ → refl)) p , e)

module In (V : AbGroup ℓ-zero) (two : Two V) where
  private module G = AbGroupStr (snd V)

  record Frame : Type₁ where
    constructor frame
    field
      index : ℕ
      read : AbGroupHom (cube index) V
  open Frame public
  space : Frame → AbGroup ℓ-zero
  space = λ i → cube (index i)
  initial = frame 0 trivGroupHom
  Arrow : Frame → Frame → Type₀
  Arrow i j = Σ[ h ∈ AbGroupHom (space i) (space j) ] compGroupHom h (read j) ≡ read i

  adjoin : (i : Frame) (v : fst V) →
    Σ[ j ∈ Frame ] Arrow i j × (Σ[ x ∈ fst (space j) ] fst (read j) x ≡ v)
  adjoin (frame n f) v = frame (suc n) next ,
    (((λ x → (0 , tt) , x) , makeIsGroupHom (λ _ _ → refl)) , GroupHom≡ (funExt λ x → G.+IdL _)) ,
    ((1 , tt) , C.0g n) , cong (v G.+_) (pres1 (snd f)) ∙ G.+IdR v
    where
    next : AbGroupHom (cube (suc n)) V
    next = addGroupHom (cube (suc n)) V
      (compGroupHom (fst , makeIsGroupHom (λ _ _ → refl)) (Line.map V two v))
      (compGroupHom (snd , makeIsGroupHom (λ _ _ → refl)) f)

  clear : (i : Frame) (x : fst (space i)) → fst (read i) x ≡ G.0g →
    Σ[ h ∈ AbGroupHom (space i) (space i) ] (compGroupHom h (read i) ≡ read i) ×
      (fst h x ≡ C.0g (index i))
  clear (frame n f) x e with detect n x
  ... | inl p = idGroupHom , GroupHom≡ refl , p
  ... | inr (p , q) = h , GroupHom≡ (funExt preserves) ,
    cong (C._+_ n x) (cong (fst m) q) ∙ twice n x
    where
    m : AbGroupHom ℤ/2 (cube n)
    m = Line.map (cube n) (twice n) x
    h : AbGroupHom (cube n) (cube n)
    h = addGroupHom (cube n) (cube n) idGroupHom (compGroupHom p m)
    erased : (a : fst ℤ/2) → fst f (fst m a) ≡ G.0g
    erased = ℤ/2-elim (pres1 (snd f)) e
    preserves : (y : fst (cube n)) → fst f (fst h y) ≡ fst f y
    preserves y = pres· (snd f) y (fst m (fst p y))
      ∙ cong (fst f y G.+_) (erased (fst p y)) ∙ G.+IdR _
