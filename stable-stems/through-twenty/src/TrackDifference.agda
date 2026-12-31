{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TrackDifference where

-- Difference of two tracks with a null endpoint. We measure the
-- difference as a spherical class and retain both whiskering laws.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; lCancel; assoc; symDistr; cong-∙)
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; suspFun∙; toSusp; ΩSuspAdjointIso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; ∙Π)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open ST using (∣_∣₂)

private
  variable X Y A B : Type₀

infix 3 _∼_
infixr 30 _＊_
infixr 35 _◁ᵗ_ _▷ᵗ_

_∼_ : {X A : Type₀} → (X → A) → (X → A) → Type₀
f ∼ g = (x : _) → f x ≡ g x

_＊_ : {f g h : X → A} → f ∼ g → g ∼ h → f ∼ h
(p ＊ q) x = p x ∙ q x

_◁ᵗ_ : (f : A → B) {g h : X → A} → g ∼ h → (f ∘ g) ∼ (f ∘ h)
(f ◁ᵗ p) x = cong f (p x)

_▷ᵗ_ : {g h : X → A} → g ∼ h → (k : Y → X) → (g ∘ k) ∼ (h ∘ k)
(p ▷ᵗ k) y = p (k y)

rev : {f g : X → A} → f ∼ g → g ∼ f
rev p x = sym (p x)

stop : {A : Pointed₀} {X : Type₀} → (X → typ A) → Type₀
stop {A} f = f ∼ (λ _ → pt A)

push : {A B : Pointed₀} (f : A →∙ B) {u : X → typ A} → stop {A} u → stop {B} (fst f ∘ u)
push f p x = cong (fst f) (p x) ∙ snd f

private
  abstract
    combine : {a b : A} (p q r : a ≡ b) →
      (sym p ∙ q) ∙ (sym q ∙ r) ≡ sym p ∙ r
    combine p q r = sym (assoc _ _ _) ∙ cong (sym p ∙_) (compPathl-cancel q r)

    prefix : {a b c : A} (u : a ≡ b) (p q : b ≡ c) →
      sym (u ∙ p) ∙ (u ∙ q) ≡ sym p ∙ q
    prefix u p q = cong (_∙ (u ∙ q)) (symDistr _ _)
      ∙ sym (assoc _ _ _) ∙ cong (sym p ∙_) (compPathl-cancel (sym u) q)

module At (n : ℕ) (A : Pointed₀) (c : isConnected 3 (typ A)) where
  S = S₊∙ (suc n)
  G = π'Gr (suc n) A
  module M = GroupStr (snd G)
  open M renaming (_·_ to _+_)

  read : (typ S → pt A ≡ pt A) → S₊∙ (suc (suc n)) →∙ A
  fst (read p) north = pt A
  fst (read p) south = pt A
  fst (read p) (merid x i) = p x i
  snd (read p) = refl

  private
    abstract
      based : (p : typ S → pt A ≡ pt A) (e : p (pt S) ≡ refl) (a : typ S) →
        fst (Ω→ (read p)) (toSusp S a) ≡ p a
      based p e a = cong (λ u → fst u a) (Iso.ret (ΩSuspAdjointIso {A = S} {B = A}) (p , e))

      sum₀ : (p q : typ S → pt A ≡ pt A) →
        p (pt S) ≡ refl → q (pt S) ≡ refl → ∙Π (read p) (read q) ≡ read (λ x → p x ∙ q x)
      sum₀ p q e d = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → λ j →
          cong₂ _∙_ (based p e x) (based q d x) j i }) , refl)

  Stop : (typ S → typ A) → Type₀
  Stop = stop {A}

  measure : {f : typ S → typ A} → Stop f → Stop f → fst G
  measure p q = ∣ read (λ x → sym (p x) ∙ q x) ∣₂

  δ : {f g : typ S → typ A} → f ∼ g → f ∼ g → Stop g → fst G
  δ p q u = measure (p ＊ u) (q ＊ u)

  abstract
    add : {f : typ S → typ A} (p q r : Stop f) → measure p q + measure q r ≡ measure p r
    add p q r = Tr.rec (is-set _ _) (λ e → Tr.rec (is-set _ _) (λ d →
      cong ∣_∣₂ (sum₀ l m e d ∙ cong read (funExt λ x → combine (p x) (q x) (r x))))
      (collapse m)) (collapse l)
      where
      l m : typ S → pt A ≡ pt A
      l x = sym (p x) ∙ q x
      m x = sym (q x) ∙ r x
      collapse : (h : typ S → pt A ≡ pt A) → Tr.∥ h (pt S) ≡ refl ∥ 1
      collapse h = fst (isConnectedPath 1 (isConnectedPath 2 c _ _) (h (pt S)) refl)

    drop : {f g : typ S → typ A} (v : f ∼ g) (p q : Stop g) →
      measure (v ＊ p) (v ＊ q) ≡ measure p q
    drop v p q = cong ∣_∣₂ (cong read (funExt λ x → prefix (v x) (p x) (q x)))

    same : {f : typ S → typ A} (p : Stop f) → measure p p ≡ 1g
    same p = cong ∣_∣₂ (cong read (funExt λ x → lCancel (p x)) ∙
      ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl))

    flip : {f : typ S → typ A} (p q : Stop f) → measure p q ≡ inv (measure q p)
    flip p q = GroupTheory.invUniqueR G {g = measure q p} (add q p q ∙ same q)

    independent : {f g : typ S → typ A} (p q : f ∼ g) (u v : Stop g) →
      δ p q u ≡ δ p q v
    independent p q u v = GroupTheory.·CancelR G (measure u v)
      (cong (δ p q u +_) (sym (drop q u v)) ∙ add _ _ _
        ∙ sym (add (p ＊ u) (p ＊ v) (q ＊ v))
        ∙ cong (_+ δ p q v) (drop p u v) ∙ π'-comm n {A = A} _ _)

    finish : {f g : typ S → typ A} (p q : f ∼ g) (u v b : Stop g) →
      measure (p ＊ u) (q ＊ v) ≡ δ p q b + measure u v
    finish p q u v b = sym (add (p ＊ u) (q ＊ u) (q ＊ v))
      ∙ cong₂ _+_ (independent p q u b) (drop q u v)

    terminal : {f : typ S → typ A} (p q : Stop f) → δ p q (λ _ → refl) ≡ measure p q
    terminal p q = cong₂ measure (funExt λ x → sym (rUnit (p x))) (funExt λ x → sym (rUnit (q x)))

    split : {f g h : typ S → typ A} (p q : f ∼ g) (u v : g ∼ h) (b : Stop g) (d : Stop h) →
      δ (p ＊ u) (q ＊ v) d ≡ δ p q b + δ u v d
    split p q u v b d = cong₂ measure (funExt λ x → sym (assoc (p x) (u x) (d x)))
      (funExt λ x → sym (assoc (q x) (v x) (d x))) ∙ finish p q _ _ b

  pre : (m : ℕ) (k : S₊ (suc m) → typ S) → fst G → fst (π'Gr (suc m) A)
  pre m k = ST.map (_∘∙ suspFun∙ k)

module Before (n m : ℕ) (A : Pointed₀) (c : isConnected 3 (typ A))
  (k : S₊ (suc m) → S₊ (suc n)) where
  module X = At n A c
  module Y = At m A c
  abstract
    measure : {f : typ X.S → typ A} (p q : X.Stop f) →
      X.pre m k (X.measure p q) ≡ Y.measure (p ▷ᵗ k) (q ▷ᵗ k)
    measure p q = cong ∣_∣₂ (ΣPathP
      (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , sym (rUnit refl)))

    δ : {f g : typ X.S → typ A} (p q : f ∼ g) (u : X.Stop g) →
      X.pre m k (X.δ p q u) ≡ Y.δ (p ▷ᵗ k) (q ▷ᵗ k) (u ▷ᵗ k)
    δ p q u = measure (p ＊ u) (q ＊ u)

module After (n : ℕ) {A B : Pointed₀} (c : isConnected 3 (typ A)) (d : isConnected 3 (typ B))
  (F : A →∙ B) where
  module X = At n A c
  module Y = At n B d
  post = fst (π'∘∙Hom (suc n) F)

  private
    abstract
      loop : {f : typ X.S → typ A} (p q : X.Stop f) →
        F ∘∙ X.read (λ x → sym (p x) ∙ q x) ≡
          Y.read (λ x → sym (push F p x) ∙ push F q x)
      loop p q = ΣPathP {y = middle} (funExt (λ { north → refl ; south → refl
        ; (merid x i) → λ j → cong-∙ (fst F) (sym (p x)) (q x) j i }) , sym (lUnit (snd F)))
        ∙ ΣPathP (funExt (λ { north → snd F ; south → snd F
          ; (merid x i) → λ j → (sym (compPath-filler (cong (fst F) (p x)) (snd F) j)
            ∙ compPath-filler (cong (fst F) (q x)) (snd F) j) i }) , λ i j → snd F (i ∨ j))
        where
        middle : S₊∙ (suc (suc n)) →∙ B
        fst middle north = fst F (pt A)
        fst middle south = fst F (pt A)
        fst middle (merid x i) = (sym (cong (fst F) (p x)) ∙ cong (fst F) (q x)) i
        snd middle = snd F

  abstract
    measure : {f : typ X.S → typ A} (p q : X.Stop f) →
      post (X.measure p q) ≡ Y.measure (push F p) (push F q)
    measure p q = cong ∣_∣₂ (loop p q)

    δ : {f g : typ X.S → typ A} (p q : f ∼ g) (u : X.Stop g) →
      post (X.δ p q u) ≡ Y.δ (fst F ◁ᵗ p) (fst F ◁ᵗ q) (push F u)
    δ p q u = measure (p ＊ u) (q ＊ u) ∙ cong₂ Y.measure (adjust p) (adjust q)
      where
      adjust : {f g : typ X.S → typ A} (r : f ∼ g) {v : X.Stop g} →
        push F (r ＊ v) ≡ ((fst F ◁ᵗ r) ＊ push F v)
      adjust r {v} = funExt λ x → cong (_∙ snd F) (cong-∙ (fst F) (r x) (v x)) ∙ sym (assoc _ _ _)
