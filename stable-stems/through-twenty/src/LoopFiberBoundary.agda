{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LoopFiberBoundary where

-- An exactness argument before truncation, including the boundary
-- as a pointed map, so that one can iterate the argument on loops.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma using (ΣPathP; fiberProjEquiv; _×_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^_; Ω^→; Ω^→∘∙; Ω^→const; isEquivΩ^→)
import Cubical.Homotopy.Group.LES as LES

private variable A B C : Pointed₀

proj : (f : A →∙ B) → fiber∙ f →∙ A
proj f = fst , refl

δ : (f : A →∙ B) → Ω B →∙ fiber∙ f
δ {A = A} f = (λ y → pt A , snd f ∙ y) , ΣPathP (refl , sym (rUnit (snd f)))

private
  module Raw {A : Pointed₀} {Y : Type₀} (f : typ A → Y) where
    Y∙ : Pointed₀
    Y∙ = Y , f (pt A)
    q : A →∙ Y∙
    q = f , refl
    d : Ω Y∙ →∙ fiber∙ q
    d = (λ p → pt A , p) , refl
    strict : δ q ≡ d
    fst (strict i) p = pt A , sym (lUnit p) i
    snd (strict i) j = pt A , lUnit refl (~ i ∧ ~ j)

    loop : Ω→ q ≡ (cong f , refl)
    loop = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ p →
      sym (doubleCompPath-filler refl (cong f p) refl))

    up : Ω Y∙ ≃∙ fiber∙ (proj q)
    up = fiberProjEquiv (typ A) (λ a → f a ≡ pt Y∙) (pt A) , refl

    read : proj (proj q) ∘∙ ≃∙map up ≡ δ q
    read = ΣPathP (refl , sym (rUnit refl)) ∙ sym strict

    recover : (y : typ (Ω Y∙)) → fst (δ q) y ≡ pt (fiber∙ q) →
      Σ[ x ∈ typ (Ω A) ] fst (Ω→ q) x ≡ y
    recover y p = cong fst t , cong (λ h → fst h (cong fst t)) loop
      ∙ rUnit (cong f (cong fst t)) ∙ Square→compPath (λ i j → snd (t i) j) ∙ sym (rUnit y)
      where
      t : fst d y ≡ pt (fiber∙ q)
      t = sym (cong (λ h → fst h y) strict) ∙ p

    zero : δ q ∘∙ Ω→ q ≡ const∙ _ _
    zero = cong₂ _∘∙_ strict loop ∙ ΣPathP (refl , sym (rUnit refl)) ∙ cut
      where
      cut : ((λ p → pt A , cong f p) , refl) ≡ const∙ (Ω A) (fiber∙ q)
      fst (cut i) p = p i , λ j → f (p (i ∨ j))
      snd (cut i) = refl

sequence : (f : A →∙ B) → Σ[ e ∈ (Ω B ≃∙ fiber∙ (proj f)) ] proj (proj f) ∘∙ ≃∙map e ≡ δ f
sequence {A} {B} = →∙J {A = A} {B = typ B}
  (λ y f → Σ[ e ∈ (Ω (typ B , y) ≃∙ fiber∙ (proj f)) ] proj (proj f) ∘∙ ≃∙map e ≡ δ f)
  (λ g → Raw.up {A} g , Raw.read {A} g)

recover : (f : A →∙ B) → (y : typ (Ω B)) → fst (δ f) y ≡ pt (fiber∙ f) →
  Σ[ x ∈ typ (Ω A) ] fst (Ω→ f) x ≡ y
recover {A} {B} = →∙J {A = A} {B = typ B}
  (λ b f → (y : typ (Ω (typ B , b))) → fst (δ f) y ≡ pt (fiber∙ f) →
    Σ[ x ∈ typ (Ω A) ] fst (Ω→ f) x ≡ y) (Raw.recover {A})

consecutive : (f : A →∙ B) → δ f ∘∙ Ω→ f ≡ const∙ _ _
consecutive {A} {B} = →∙J {A = A} {B = typ B} (λ y f → δ f ∘∙ Ω→ f ≡ const∙ _ _) (Raw.zero {A})

Triangle : (u : A →∙ B) (f : A →∙ C) (g : B →∙ C) → Type₀
Triangle u f g = Σ[ v ∈ (fiber∙ f →∙ fiber∙ g) ]
  (proj g ∘∙ v ≡ u ∘∙ proj f) × (v ∘∙ δ f ≡ δ g)

private
  module Plain {A : Pointed₀} {Y Z : Type₀} (u : typ A → Y) (g : Y → Z) where
    module U = Raw {A} u
    module Q = Raw {U.Y∙} g
    module R = Raw {A} (λ a → g (u a))
    v : fiber∙ R.q →∙ fiber∙ Q.q
    v = (λ { (a , p) → u a , p }) , refl

    simple : Triangle U.q R.q Q.q
    simple = v , refl , cong (v ∘∙_) R.strict ∙ ΣPathP (refl , sym (rUnit refl)) ∙ sym Q.strict

    exact : Triangle U.q (Q.q ∘∙ U.q) Q.q
    exact = subst (λ q → Triangle U.q q Q.q) (ΣPathP (refl , rUnit refl)) simple

triangle : (u : A →∙ B) (f : A →∙ C) (g : B →∙ C) → g ∘∙ u ≡ f → Triangle u f g
triangle {A} {B} {C} u f g e = subst (λ q → Triangle u q g) e (coherent u g)
  where
  coherent : {b : typ B} (v : A →∙ (typ B , b)) → {c : typ C} (w : (typ B , b) →∙ (typ C , c)) →
    Triangle v (w ∘∙ v) w
  coherent = →∙J {A = A} {B = typ B}
    (λ b v → {c : typ C} (w : (typ B , b) →∙ (typ C , c)) → Triangle v (w ∘∙ v) w)
    (λ t → →∙J {A = (typ B , t (pt A))} {B = typ C}
      (λ c w → Triangle (t , refl) (w ∘∙ (t , refl)) w) (Plain.exact {A} t))

module Loops (k : ℕ) {A B : Pointed₀} (f : A →∙ B) where
  private
    e = LES.Ω^Fibre≃∙ k f
    p = proj f

  kernel : (x : typ ((Ω^ k) (fiber∙ f))) →
    fst (Ω^→ k f) (fst (Ω^→ k p) x) ≡ pt ((Ω^ k) B)
  kernel x = cong (fst (Ω^→ k f)) (sym (cong (λ h → fst h x) (LES.Ω^fibf→A≡ k f)))
    ∙ snd (fst (fst e) x)

  preimage : (x : typ ((Ω^ k) A)) → fst (Ω^→ k f) x ≡ pt ((Ω^ k) B) →
    Σ[ y ∈ typ ((Ω^ k) (fiber∙ f)) ] fst (Ω^→ k p) y ≡ x
  preimage x t = invEq (fst e) (x , t) ,
    sym (cong (λ h → fst h (invEq (fst e) (x , t))) (LES.Ω^fibf→A≡ k f))
      ∙ cong fst (secEq (fst e) (x , t))

module Image (k : ℕ) {A B : Pointed₀} (f : A →∙ B) where
  private p = proj f

  boundary : (x : typ ((Ω^ k) (fiber∙ f))) → fst (Ω^→ k p) x ≡ pt ((Ω^ k) A) →
    Σ[ y ∈ typ ((Ω^ k) (Ω B)) ] fst (Ω^→ k (δ f)) y ≡ x
  boundary x t = let z , r = Loops.preimage k p x t in
    invEq h z , cong (λ m → fst (Ω^→ k m) (invEq h z)) (sym (snd (sequence f)))
      ∙ cong (λ m → fst m (invEq h z)) (Ω^→∘∙ k (proj p) b)
      ∙ cong (fst (Ω^→ k (proj p))) (secEq h z) ∙ r
    where
    b = ≃∙map (fst (sequence f))
    h = fst (Ω^→ k b) , isEquivΩ^→ k b (snd (fst (fst (sequence f))))

  zero-boundary : (x : typ ((Ω^ k) (Ω A))) →
    fst (Ω^→ k (δ f)) (fst (Ω^→ k (Ω→ f)) x) ≡ pt ((Ω^ k) (fiber∙ f))
  zero-boundary x = cong (λ h → fst h x)
    (sym (Ω^→∘∙ k (δ f) (Ω→ f)) ∙ cong (Ω^→ k) (consecutive f) ∙ Ω^→const k)
