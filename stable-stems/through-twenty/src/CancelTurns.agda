{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CancelTurns where

-- Cancel the two defects when a pair of conjugate even
-- permutations act on disjoint sets of coordinates.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Equiv using (fiber; isEquiv; idEquiv)
open import Cubical.Foundations.Path
  using (compPath→Square; Square→compPath; compPathl-cancel)
open import Cubical.Foundations.GroupoidLaws using (assoc; symDistr; rCancel; lUnit; rUnit; cong-∙)

module _ {X : Type₀} where
  infixr 30 _⊕_
  abstract
    _⊕_ : {x y z : X} → x ≡ y → y ≡ z → x ≡ z
    p ⊕ q = p ∙ q

    expose : {x y z : X} (p : x ≡ y) (q : y ≡ z) → p ⊕ q ≡ p ∙ q
    expose p q = refl

    unwind : {x y z : X} (k : x ≡ y) (p : x ≡ z) → k ⊕ (sym k ⊕ p) ≡ p
    unwind k p = compPathl-cancel k p

    distribute : (S : X → X) {x y z : X} (p : x ≡ y) (q : y ≡ z) →
      cong S (p ⊕ q) ≡ cong S p ⊕ cong S q
    distribute S p q = cong-∙ S p q

    direct : (S : X → X) (p : S ≡ idfun X)
      (D : (x : X) → x ≡ x) (y : X) → cong S (D y) ≡ D (S y)
    direct S p D y i j = hcomp (λ k → λ
      { (i = i0) → S (D y j) ; (i = i1) → D (S y) j
      ; (j = i0) → snd (v i) k ; (j = i1) → snd (v i) k })
      (p i (D (fst (v i)) j))
      where
      good : (i : I) → isEquiv (p i)
      good i = transp (λ k → isEquiv (p (~ k ∨ i))) i (snd (idEquiv X))
      v : PathP (λ i → fiber (p i) (S y)) (y , refl) (S y , refl)
      v = isProp→PathP (λ i → isContr→isProp (isEquiv.equiv-proof (good i) (S y))) _ _

    cancel : {x a b c : X} {r : x ≡ a} {s : x ≡ b}
      {p : a ≡ x} {q : b ≡ x} {l : c ≡ a} {m : c ≡ b} →
      Square m p l q → r ⊕ p ≡ s ⊕ q →
      (r ⊕ sym l) ⊕ (m ⊕ sym s) ≡ refl
    cancel {r = r} {s} {p} {q} {l} {m} H E =
      sym (assoc r (sym l) (m ∙ sym s))
      ∙ cong (r ∙_) (assoc (sym l) m (sym s)
        ∙ cong (_∙ sym s) (Square→compPath (λ i → H (~ i)))
        ∙ sym (assoc p (sym q) (sym s))
        ∙ cong (p ∙_) (sym (symDistr s q)))
      ∙ assoc r p (sym (s ∙ q))
      ∙ cong (_∙ sym (s ∙ q)) E ∙ rCancel (s ∙ q)

    -- The two composite actions can have different endpoints.
    -- The second square records the path between them.
    change : {x a b c e z : X} {r : x ≡ c} {s : c ≡ e} {q : x ≡ e}
      (k : a ≡ b) (p : b ≡ z) (t : x ≡ a) (u : e ≡ b) →
      Square r k t (s ⊕ u) → Square r q refl s →
      Square (t ⊕ (k ⊕ p)) (u ⊕ p) q refl
    change {r = r} {s} {q} k p t u w d = compPath→Square
      (assoc q u p ∙ cong (_∙ p)
        (cong (_∙ u) (lUnit q ∙ Square→compPath d)
          ∙ sym (assoc r s u) ∙ sym (Square→compPath w))
        ∙ sym (assoc t k p) ∙ rUnit _)

    adjust : (T U : X → X) (K : (z : X) → T z ≡ U z)
      (x : X) (p : U x ≡ x) →
      Square (K (T x)) (K x) (cong T (K x ⊕ p)) (cong U (K x) ⊕ cong U p)
    adjust T U K x p = λ i j → hcomp (λ r → λ
      { (i = i0) → K (T x) j ; (i = i1) → K x j
      ; (j = i0) → T ((K x ∙ p) i) ; (j = i1) → cong-∙ U (K x) p r i })
      (K ((K x ∙ p) i) j)

    compare : (S : X → X) (p : S ≡ idfun X)
      (A : X → X) (h : (z : X) → A z ≡ z)
      (R : (z : X) → z ≡ A z) (x : X) →
      R (S x) ⊕ h (S x) ≡ cong S (R x) ⊕ cong S (h x)
    compare S p A h R x = sym (direct S p (λ z → R z ∙ h z) x)
      ∙ cong-∙ S (R x) (h x)

    collapse : (f g : X → X) (p : f ≡ g)
      {x : X} (q : x ≡ x) → cong f q ≡ refl → cong g q ≡ refl
    collapse f g p {x} q = subst (λ u → cong u q ≡ refl) p

    project : (f : X → X) (p : f ≡ idfun X)
      {x y : X} (r : x ≡ y) (s : y ≡ x) →
      cong f r ∙ cong f s ≡ refl → r ⊕ s ≡ refl
    project f p r s e = collapse f (idfun X) p (r ⊕ s)
      (cong-∙ f r s ∙ e)
