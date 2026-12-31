{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedHopfInterchange where

-- If Sᵈ × Sᵗ → Sᵈ extends (id,g) and d and d+t are odd,
-- the two sign changes cancel. Thus the suspended smash of g
-- with the identity has zero Whitehead square.

open import Cubical.Foundations.Prelude

private module MixedHopfDeviation where
  -- Take the Hopf deviation in two variables. The two orders differ by
  -- the Whitehead commutator on the cross terms of the square.

  open import Cubical.HITs.Sn.Multiplication using (_⌣S_)

  private module PairedCupFactors where
    -- A function of several sphere variables with values in a loop space
    -- descends through the iterated smash when it is trivial on each axis.
    -- The witnesses need no compatibility at intersections of the axes.

    open import Cubical.Data.Nat.Base using (ℕ; _+_)
    open import Cubical.HITs.Sn.Base using (S₊; ptSn)
    import ReducedCupFactors

    module For {X : Type₀} (x : X) where
      private
        L = x ≡ x
        open ReducedCupFactors.For x

      module Pairs (n m : ℕ) where
        private
          A = S₊ n
          D = S₊ m
          z = ptSn m
          B = S₊ (n + m)
          o = ptSn n
          e = ptSn (n + m)
        abstract
          descend : (f : A → D → A → D → L) →
            ((b : D) (c : A) (d : D) → f o b c d ≡ refl) → ((a c : A) (d : D) → f a z c d ≡ refl) →
            ((a : A) (b d : D) → f a b o d ≡ refl) → ((a : A) (b : D) (c : A) → f a b c z ≡ refl) →
            Σ[ h ∈ (S₊ ((n + m) + (n + m)) → L) ]
             ((a : A) (b : D) (c : A) (d : D) → h ((a ⌣S b) ⌣S (c ⌣S d)) ≡ f a b c d)
          descend f p q r s = fst top , λ a b c d →
            snd top (a ⌣S b) (c ⌣S d) ∙ snd (right (a ⌣S b)) c d ∙ snd (left c d) a b
            where
            left : (c : A) (d : D) → Σ[ g ∈ (B → L) ] ((a : A) (b : D) → g (a ⌣S b) ≡ f a b c d)
            left = λ c d → factor n m (λ a b → f a b c d) (λ b → p b c d) (λ a → q a c d)
            u : B → A → D → L
            u x c d = fst (left c d) x
            right : (x : B) → Σ[ g ∈ (B → L) ] ((c : A) (d : D) → g (c ⌣S d) ≡ u x c d)
            right = λ x → factor n m (u x)
              (λ d → ext n m {f = λ y → u y o d} {g = λ _ → refl}
                (λ a b → snd (left o d) a b ∙ r a b d) x)
              (λ c → ext n m {f = λ y → u y c z} {g = λ _ → refl}
                (λ a b → snd (left c z) a b ∙ s a b c) x)
            v : B → B → L
            v x = fst (right x)
            open import Cubical.HITs.Sn.Multiplication using (IdR⌣S)
            top : Σ[ h ∈ (S₊ ((n + m) + (n + m)) → L) ] ((x y : B) → h (x ⌣S y) ≡ v x y)
            top = factor (n + m) (n + m) v
              (ext n m {f = v e} {g = λ _ → refl} λ c d → snd (right e) c d
                ∙ cong (fst (left c d)) (sym (IdR⌣S {n} z)) ∙ snd (left c d) o z ∙ p z c d)
              (λ x → cong (v x) (sym (IdR⌣S {n} z)) ∙ snd (right x) o z
                ∙ ext n m {f = λ y → u y o z} {g = λ _ → refl}
                  (λ a b → snd (left o z) a b ∙ r a b z) x)

  open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
  open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
  open import DeviationInterchange

  import SphereOverlap

  module On (n m : ℕ) where
    d = suc (suc n)
    A = S₊ d
    o = ptSn d
    t = suc (suc m)
    B = S₊ t
    p = ptSn t
    C = S₊ ((d + t) + (d + t))

    module With (g : B → A) (point : g p ≡ o) (μ : A → B → A)
                (unit-l : (b : B) → μ o b ≡ g b) (unit-r : (a : A) → μ a p ≡ a)
                {X : Type₀} (x : X) where
      private
        L = x ≡ x
        module R = PairedCupFactors.For x
        commute = SphereOverlap.For.commute x (S₊∙ (suc n))
        commute' = SphereOverlap.For.commute x (S₊∙ (suc m))

      module One (f : A → A → L) (left : (a : A) → f o a ≡ refl) (right : (a : A) → f a o ≡ refl) where
        D : A → B → A → L
        D a b c = δ (f a c) (f (g b) c) (f (μ a b) c)

        F : A → B → A → B → L
        F a b c e = δ (D a b c) (D a b (g e)) (D a b (μ c e))

        abstract
          base-l : (v : A) → f (g p) v ≡ refl
          base-l v = cong (λ z → f z v) point ∙ left v
          base-r : (v : A) → f v (g p) ≡ refl
          base-r v = cong (f v) point ∙ right v
          D₁ : (b : B) (c : A) → D o b c ≡ refl
          D₁ b c = δ-L (left c) (cong (λ z → f z c) (unit-l b))
          D₂ : (a c : A) → D a p c ≡ refl
          D₂ a c = δ-R (base-l c) (cong (λ z → f z c) (unit-r a))
          D₃ : (a : A) (b : B) → D a b o ≡ refl
          D₃ a b = δ-unit (right a) (right (g b)) (right (μ a b))

          F₁ : (b : B) (c : A) (e : B) → F o b c e ≡ refl
          F₁ b c e = δ-unit (D₁ b c) (D₁ b (g e)) (D₁ b (μ c e))
          F₂ : (a c : A) (e : B) → F a p c e ≡ refl
          F₂ a c e = δ-unit (D₂ a c) (D₂ a (g e)) (D₂ a (μ c e))
          F₃ : (a : A) (b e : B) → F a b o e ≡ refl
          F₃ a b e = δ-L (D₃ a b) (cong (D a b) (unit-l e))
          F₄ : (a : A) (b : B) (c : A) → F a b c p ≡ refl
          F₄ a b c = δ-R (cong (D a b) point ∙ D₃ a b) (cong (D a b) (unit-r c))

          factors : Σ[ k ∈ (C → L) ] ((a : A) (b : B) (c : A) (e : B) → k ((a ⌣S b) ⌣S (c ⌣S e)) ≡ F a b c e)
          factors = R.Pairs.descend d t F F₁ F₂ F₃ F₄

      module Both (f : A → A → L) (left : (a : A) → f o a ≡ refl) (right : (a : A) → f a o ≡ refl) where
        open One f left right public
        module Rev = One (λ a b → f b a) right left

        abstract
          transpose : ((a b : A) → f b a ≡ sym (f a b)) →
            (a : A) (b : B) (c : A) (e : B) → Rev.F a b c e ≡ sym (F a b c e)
          transpose flip a b c e =
            cong₃ δ (step c) (step (g e)) (step (μ c e))
            ∙ reverse (D a b c) (D a b (g e)) (D a b (μ c e)) (common c) (common (g e))
              (commute (λ z → D z b c) (λ z → D z b (g e)) (D₁ b c) (D₁ b (g e)) a)
            where
            step : (t : A) → Rev.D a b t ≡ sym (D a b t)
            step t = cong₃ δ (flip a t) (flip (g b) t) (flip (μ a b) t)
              ∙ reverse (f a t) (f (g b) t) (f (μ a b) t)
                (commute (f a) (λ z → sym (f (μ a b) z)) (right a) (cong sym (right (μ a b))) t)
                (commute (f (g b)) (λ z → sym (f (μ a b) z)) (right (g b)) (cong sym (right (μ a b))) t)
                (commute (f a) (f (g b)) (right a) (right (g b)) t)
            common : (t : A) → D a b t ∙ sym (D a b (μ c e)) ≡ sym (D a b (μ c e)) ∙ D a b t
            common t = commute (λ z → D z b t) (λ z → sym (D z b (μ c e)))
              (D₁ b t) (cong sym (D₁ b (μ c e))) a

          cross-term : (a : A) (b : B) (c : A) (e : B) →
            f a (g e) ∙ (F a b c e ∙ sym (Rev.F c e a b)) ∙ f (g b) c ≡ f (g b) c ∙ f a (g e)
          cross-term a b c e = discrepancy (f a (g e)) (f (g b) c) (F a b c e) (Rev.F c e a b)
            (interchange (f a c) (f a (g e)) (f (g b) c) (f (g b) (g e))
               (f a (μ c e)) (f (g b) (μ c e)) (f (μ a b) c) (f (μ a b) (g e)) (f (μ a b) (μ c e))
               (commute (λ z → f z (g e)) (λ z → D z b c) (left (g e)) (D₁ b c) a)
               (commute' (λ z → D a z (g e)) (λ z → f (g z) c) (D₂ a (g e)) (base-l c) b)
               (commute (f (g b)) (λ z → Rev.D z e a) (right (g b)) (Rev.D₁ e a) c)
               (commute' (λ z → Rev.D c z (g b)) (λ z → f a (g z)) (Rev.D₂ c (g b)) (base-r a) e)
               (commute (Rev.D c e) (λ z → D z b c) (Rev.D₃ c e) (D₁ b c) a)
               (commute' (λ z → D a z (g e)) (λ z → Rev.D c e (g z)) (D₂ a (g e))
                 (cong (Rev.D c e) point ∙ Rev.D₃ c e) b))
            (commute (λ z → Rev.F c e z b) (λ z → f z (g e)) (Rev.F₃ c e b) (left (g e)) a)
            (commute' (Rev.F c e a) (λ z → f (g z) c) (Rev.F₄ c e a) (base-l c) b)

open import Cubical.Foundations.GroupoidLaws using (rCancel; lUnit; assoc)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; isSetℕ; +-comm)
open import Cubical.HITs.Sn using (S₊; ptSn; σS; σ-invSphere; invSphere)
open import Cubical.HITs.Susp using (merid)
open import Cubical.HITs.Sn.Multiplication
  using (_⌣S_; -S^; comm⌣S; -S^·2; IdL⌣S)

open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import ModTwoSphereSwap using (module Invert)

private
  abstract
    negate : (d k : ℕ) (odd : d · d ≡ suc (k + k)) (u v : S₊ d) → v ⌣S u ≡ invSphere (u ⌣S v)
    negate d k odd u v = comm⌣S v u
      ∙ cong (λ p → subst S₊ p (-S^ (d · d) (u ⌣S v)))
          (isSetℕ (d + d) (d + d) (+-comm d d) refl) ∙ transportRefl _
      ∙ cong (λ l → -S^ l (u ⌣S v)) odd ∙ cong invSphere (-S^·2 k (u ⌣S v))

    reverse-right : {X : Type₀} {x : X} (q p : x ≡ x) → q ∙ sym p ≡ sym p ∙ q → q ∙ p ≡ p ∙ q
    reverse-right q p e = cong (_∙ p) (sym (compPathl-cancel p q) ∙ cong (p ∙_) (sym e))
      ∙ sym (assoc p _ p) ∙ cong (p ∙_) (compPathr-cancel p q)

module On (n m : ℕ) where
  private module O = MixedHopfDeviation.On n m
  open O using (A; B; C; o; p; d; t)
  r = d + d
  s = d + t
  L = ptSn (suc r) ≡ ptSn (suc r)
  f : A → A → L
  f a b = σS (a ⌣S b)

  private
    abstract
      left : (b : A) → f o b ≡ refl
      left b = rCancel (merid (ptSn r))
      right : (a : A) → f a o ≡ refl
      right a = cong σS (IdL⌣S {n = d} {m = d} a) ∙ rCancel (merid (ptSn r))

  module With (i j : ℕ) (odd : d · d ≡ suc (i + i)) (sum-odd : s · s ≡ suc (j + j))
    (g : B → A) (point : g p ≡ o) (μ : A → B → A)
    (unit-l : (b : B) → μ o b ≡ g b) (unit-r : (a : A) → μ a p ≡ a) where
    private
      module P = O.With.Both g point μ unit-l unit-r (ptSn (suc r)) f left right
      h : C → L
      h = fst P.factors

      abstract
        flip : (a b : A) → f b a ≡ sym (f a b)
        flip a b = cong σS (negate d i odd a b) ∙ σ-invSphere _ (a ⌣S b)

        pointed : h (ptSn (s + s)) ≡ refl
        pointed = snd P.factors o p o p ∙ P.F₁ p o p

        turn : (a : A) (b : B) (c : A) (e : B) → P.Rev.F c e a b ≡ P.F a b c e
        turn a b c e = P.transpose flip c e a b ∙ cong sym
          (sym (snd P.factors c e a b) ∙ cong h (negate s j sum-odd (a ⌣S b) (c ⌣S e))
            ∙ Invert.reflects ((n + t) + s) (S₊∙ (suc r)) h pointed ((a ⌣S b) ⌣S (c ⌣S e))
            ∙ cong sym (snd P.factors a b c e))

    abstract
      commute : (a : A) (e : B) (c : A) (b : B) → f a (g e) ∙ f c (g b) ≡ f c (g b) ∙ f a (g e)
      commute a e c b = reverse-right (f a (g e)) (f c (g b))
        (cong (f a (g e) ∙_) (sym (flip c (g b)) ∙ lUnit _
          ∙ cong (_∙ f (g b) c) (sym (rCancel (P.F a b c e))
            ∙ cong (λ z → P.F a b c e ∙ sym z) (sym (turn a b c e))))
         ∙ P.cross-term a b c e ∙ cong (_∙ f a (g e)) (flip c (g b)))
