{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DiagonalWhitehead where

-- Evaluate the diagonal path family by a Whitehead product in the fibre.
-- Keeping the family over X is essential. A choice of contractions separately
-- at each point would lose the transition around the right circle.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Path using (Square→compPath; compPath→Square)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.HITs.Join using (join; inl; inr; push)

private
  variable ℓ ℓ' ℓ'' : Level

  -- A path whose first coordinate is contractible to the constant path
  -- can be replaced by a path in one fibre.
  vertical : {X : Type ℓ} {P : X → Type ℓ'} {o : X} {u v : P o}
    (p : Path (Σ X P) (o , u) (o , v)) → cong fst p ≡ refl
    → Σ[ q ∈ u ≡ v ] cong (λ z → o , z) q ≡ p
  vertical {P = P} {o} {u} {v} p h =
    subst D h d , λ i j → h (~ i) j , subst-filler D h d (~ i) j
    where
    D : o ≡ o → Type _
    D r = PathP (λ i → P (r i)) u v
    d : D (cong fst p)
    d i = snd (p i)

  paste : {F : Type ℓ} {u v : F}
    (r : u ≡ v) (a b : v ≡ v) (g : u ≡ u) (h k : u ≡ v)
    → h ≡ r ∙ a → Square r r g (sym b) → Square h k g (sym b)
    → Square k (b ∙ a) r b
  paste r a b g h k eh s t = compPath→Square
    (assoc r b a ∙ cong (_∙ a) rb ∙ sym (assoc (sym g) r a)
     ∙ cong (sym g ∙_) (sym eh) ∙ hk)
    where
    rb : r ∙ b ≡ sym g ∙ r
    rb = sym (Square→compPath (λ i j → s (~ i) j))
    hk : sym g ∙ h ≡ k ∙ b
    hk = Square→compPath (λ i j → t (~ i) j)

module On {X : Type ℓ} {B : Type ℓ'} {Z : Type ℓ''}
  (o : X) (t : X → B) (a : (x : X) → Z → x ≡ x)
  (α : Z → Path (fiber t (t o)) (o , refl) (o , refl))
  (lift : (z : Z) → cong fst (α z) ≡ a o z) where

  private
    F = fiber t (t o)
    e : F
    e = o , refl

    act : (x : X) → Z → {b : B} → (t x ≡ b) → t x ≡ b
    act x z l = cong t (a x z) ∙ l

    G : Z → F → F
    G z (x , l) = x , act x z l

    move : (z : Z) (v : F) → G z v ≡ v
    move z (x , l) i = a x z i , compPath-filler' (cong t (a x z)) l (~ i)

    initial : (z : Z) → Σ[ h ∈ act o z refl ≡ refl ]
      cong (λ u → o , u) h ≡ move z e ∙ sym (α z)
    initial z = vertical (move z e ∙ sym (α z))
      (cong-∙ fst (move z e) (sym (α z)) ∙ cong (a o z ∙_) (cong sym (lift z))
      ∙ rCancel (a o z))

    contract : (z : Z) (x : X) → Type _
    contract z x = (b : B) (l : t x ≡ b) → act x z l ≡ l

    start : (z : Z) → contract z o
    start z b l = J (λ b l → act o z l ≡ l) (initial z .fst) l

    along : (z : Z) (x : X) → o ≡ x → contract z x
    along z x p = subst (contract z) p (start z)

  diagonal : (x : X) → join Z (o ≡ x) → t x ≡ t x
  diagonal x (inl z) = act x z refl
  diagonal x (inr p) = refl
  diagonal x (push z p i) = along z x p (t x) refl i

  include : (t o ≡ t o) → F
  include u = o , u

  -- Both loops are reversed in the input, giving the usual order ba.
  bracket : join Z Z → F
  bracket (inl z) = e
  bracket (inr w) = e
  bracket (push z w i) = (sym (α w) ∙ sym (α z)) i

  boundary : join Z Z → join Z (o ≡ o)
  boundary (inl z) = inl z
  boundary (inr w) = inr (cong fst (α w))
  boundary (push z w i) = push z (cong fst (α w)) i

  private
    edge : (z w : Z)
      → Square (cong include (along z o (cong fst (α w)) (t o) refl))
          (sym (α w) ∙ sym (α z)) (move z e) (sym (α w))
    edge z w = paste (move z e) (sym (α z)) (sym (α w)) (cong (G z) (α w))
      (cong include (start z (t o) refl)) _
      (cong (cong include) (JRefl (λ b l → act o z l ≡ l) (initial z .fst))
        ∙ initial z .snd)
      (λ i → move z (α w i))
      (λ i j → fst (α w i) ,
        subst-filler (contract z) (cong fst (α w)) (start z) i (t o) (snd (α w i)) j)

  evaluation : (v : join Z Z) → include (diagonal o (boundary v)) ≡ bracket v
  evaluation (inl z) = move z e
  evaluation (inr w) = sym (α w)
  evaluation (push z w j) i = edge z w i j
