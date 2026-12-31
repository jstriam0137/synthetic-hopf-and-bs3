{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaMirror where

-- Opposite defining systems which share their two contractions
-- give opposite Toda values. All comparison data may be unpointed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (assoc; cong-∙)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr; isConnectedPath; isConnectedPathP)
open import TrackDifference
import HigherStems.Toda as Toda

record Mirror {A B B' C C' D : Type₀}
  (f : B → A) (d : B' → B) (g : D → B')
  (h : C → A) (e : C' → C) (k : D → C') : Type₀ where
  field
    a : A
    b : B
    c : C
    u : f b ≡ a
    v : h c ≡ a
    l : (f ∘ d) ∼ (λ _ → a)
    r : (d ∘ g) ∼ (λ _ → b)
    t : (h ∘ e) ∼ (λ _ → a)
    s : (e ∘ k) ∼ (λ _ → c)
    bridge : (f ∘ d ∘ g) ∼ (h ∘ e ∘ k)
    side : (z : D) → l (g z) ≡ bridge z ∙ cong h (s z) ∙ v
    other : (z : D) → cong f (r z) ∙ u ≡ bridge z ∙ t (k z)

private
  abstract
    base : {A : Type₀} → isConnected 3 A → (x y : A) → T.∥ x ≡ y ∥₁
    base c x y = Tr.rec T.squash₁ (λ p → T.∣ p ∣₁)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 1 c) x y))

    forget : {A X : Pointed₀} → isConnected 3 (typ A) → (f : X →∙ A) →
      (s : stop {A} (fst f)) → T.∥ Σ[ p ∈ f ≡ const∙ _ _ ] ((x : typ X) → (λ i → fst (p i) x) ≡ s x) ∥₁
    forget {A} {X} c f s = Tr.rec T.squash₁ (λ p → T.∣ ΣPathP (funExt s , p) , (λ _ → refl) ∣₁)
      (fst (isConnectedPathP 1 {A = λ i → s (pt X) i ≡ pt A} (isConnectedPath 2 c _ _) (snd f) refl))

    match : {A B : Pointed₀} → isConnected 3 (typ A) → (f : B →∙ A) →
      {a : typ A} {b : typ B} (u : fst f b ≡ a) (l : a ≡ pt A) (r : b ≡ pt B) →
      T.∥ u ∙ l ≡ cong (fst f) r ∙ snd f ∥₁
    match c f u l r = Tr.rec T.squash₁ (λ p → T.∣ p ∣₁)
      (fst (isConnectedPath 1 (isConnectedPath 2 c _ _) (u ∙ l) (cong (fst f) r ∙ snd f)))

    glue : {A B : Pointed₀} (f : B →∙ A) {x b : typ B} {a : typ A} (p : x ≡ b) (u : fst f b ≡ a)
      (l : a ≡ pt A) (r : b ≡ pt B) → u ∙ l ≡ cong (fst f) r ∙ snd f →
      (cong (fst f) p ∙ u) ∙ l ≡ cong (fst f) (p ∙ r) ∙ snd f
    glue f p u l r e = sym (assoc _ _ _) ∙ cong (cong (fst f) p ∙_) e
      ∙ assoc _ _ _ ∙ cong (_∙ snd f) (sym (cong-∙ (fst f) p r))

module On {A B B' C C' : Pointed₀} {n : ℕ} (a : isConnected 3 (typ A))
  (b : isConnected 3 (typ B)) (c : isConnected 3 (typ C))
  (f : B →∙ A) (d : B' →∙ B) (g : S₊∙ (suc n) →∙ B')
  (h : C →∙ A) (e : C' →∙ C) (k : S₊∙ (suc n) →∙ C') where
  module X = At n A a
  module L = Toda.Bracket f d g
  module R = Toda.Bracket h e k
  Info = Mirror (fst f) (fst d) (fst g) (fst h) (fst e) (fst k)

  record Result : Type₀ where
    field
      p : L.Candidate
      q : R.Candidate
      law : fst p ≡ X.M.inv (fst q)

  module For (m : Info) (i : Mirror.a m ≡ pt A) (j : Mirror.b m ≡ pt B) (l : Mirror.c m ≡ pt C)
    (u : Mirror.u m ∙ i ≡ cong (fst f) j ∙ snd f)
    (v : Mirror.v m ∙ i ≡ cong (fst h) l ∙ snd h) where
    module M = Mirror m
    p₀ = M.l ＊ (λ _ → i)
    p₁ = M.r ＊ (λ _ → j)
    q₀ = M.t ＊ (λ _ → i)
    q₁ = M.s ＊ (λ _ → l)
    P = X.measure (p₀ ▷ᵗ fst g) (push f p₁)
    Q = X.measure (q₀ ▷ᵗ fst k) (push h q₁)

    abstract
      formula : P ≡ X.M.inv Q
      formula = cong₂ X.measure (funExt first) (funExt second)
        ∙ X.drop M.bridge _ _ ∙ X.flip _ _
        where
        first : (z : typ (S₊∙ (suc n))) → p₀ (fst g z) ≡ M.bridge z ∙ push h q₁ z
        first z = cong (_∙ i) (M.side z) ∙ sym (assoc _ _ _)
          ∙ cong (M.bridge z ∙_) (glue h (M.s z) M.v i l v)
        second : (z : typ (S₊∙ (suc n))) → push f p₁ z ≡ M.bridge z ∙ q₀ (fst k z)
        second z = sym (glue f (M.r z) M.u i j u) ∙ cong (_∙ i) (M.other z) ∙ sym (assoc _ _ _)

      obtain : T.∥ Result ∥₁
      obtain = T.rec3 T.squash₁ (λ { (t , u') (w , v') (t' , u'') →
        T.map (λ { (w' , v'') → record
          { p = P , T.∣ (t , w) , cong ∣_∣₂ (ΣPathP (funExt
            (λ { north → refl ; south → refl ; (merid x r) → λ z →
              (sym (u' (fst g x) z) ∙ cong (fst f) (v' x z) ∙ snd f) r }) , refl)) ∣₁
          ; q = Q , T.∣ (t' , w') , cong ∣_∣₂ (ΣPathP (funExt
            (λ { north → refl ; south → refl ; (merid x r) → λ z →
              (sym (u'' (fst k x) z) ∙ cong (fst h) (v'' x z) ∙ snd h) r }) , refl)) ∣₁
          ; law = formula } }) (forget c (e ∘∙ k) q₁) })
        (forget a (f ∘∙ d) p₀) (forget b (d ∘∙ g) p₁) (forget a (h ∘∙ e) q₀)

  abstract
    compare : Info → T.∥ Result ∥₁
    compare m = T.rec3 T.squash₁ (λ i j l →
      T.rec2 T.squash₁ (For.obtain m i j l)
        (match a f (Mirror.u m) i j) (match a h (Mirror.v m) i l))
      (base a _ _) (base b _ _) (base c _ _)
