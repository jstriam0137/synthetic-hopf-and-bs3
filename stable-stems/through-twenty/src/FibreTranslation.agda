{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FibreTranslation where

-- Recenter a map between homogeneous spaces at a variable point.
-- The resulting family of pointed maps controls its family of fibres.

open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr)

private module LiftDegree where
  -- A section after pullback by degree k has obstruction killed by k.
  -- Cancellation in the fibre recovers a section with prescribed value.
  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
  open import HigherStems.ScalarComposition using (degree; pinchMultiple-class)
  open import CoprimeLoops using (Cancel)

  module At (d k : ℕ) (P : typ (S₊∙ (suc (suc d))) → Type) (z : P (pt (S₊∙ (suc (suc d))))) where
    S = S₊∙ (suc (suc d))
    b = pt S
    E : Pointed₀
    E = (Σ _ P) , (b , z)
    pr : E →∙ S
    pr = fst , refl
    module Q = π'LES pr
    i = ST.∣ idfun∙ S ∣₂
    u = degree (suc d) k
    δ = Q.B→fib d
    π = Q.A→B (suc d)
    Sections = Σ[ a ∈ ((x : typ S) → P x) ] a b ≡ z
    Section : (g : S →∙ S) → Type
    Section g = Σ[ a ∈ ((x : typ S) → P (fst g x)) ] PathP (λ t → P (snd g t)) (a b) z

    private
      fibre : Iso (P b) (typ Q.fib)
      Iso.fun fibre v = (b , v) , refl
      Iso.inv fibre ((x , v) , p) = subst P p v
      Iso.ret fibre v = transportRefl v
      Iso.sec fibre ((x , v) , p) t =
        (p (~ t) , subst-filler P p v (~ t)) , λ s → p ((~ t) ∨ s)

      identify : (P b , z) ≡ Q.fib
      identify = ua∙ (isoToEquiv fibre) refl

      proj : (v : S →∙ E) → Section (pr ∘∙ v)
      proj v = (λ x → snd (fst v x)) ,
        subst (λ q → PathP (λ t → P (q t)) (snd (fst v b)) z) (rUnit (cong fst (snd v))) (λ t → snd (snd v t))

      section : (g : S →∙ S) → Section g → fiber (pr ∘∙_) g
      section g (a , p) = ((λ x → fst g x , a x) , ΣPathP (snd g , p)) , ΣPathP (refl , sym (rUnit (snd g)))

      choose : (a : (x : typ S) → P (fst u x) ≃ P b) → Section u
      choose a = (λ x → invEq (a x) v) , (λ t → p t)
        where
        r : P (fst u b)
        r = subst P (sym (snd u)) z
        v : P b
        v = fst (a b) r
        p : PathP (λ t → P (snd u t)) (invEq (a b) v) z
        p = subst (λ x → PathP (λ t → P (snd u t)) x z) (sym (retEq (a b) r))
          (λ t → subst-filler P (sym (snd u)) z (~ t))

      read : (x : fst (π'Gr (suc d) E)) → fst π x ≡ i → T.∥ Sections ∥₁
      read = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → T.squash₁)))
        (λ v p → T.map (λ q → subst Section q (proj v)) (Iso.fun ST.PathIdTrunc₀Iso p))

    abstract
      lift : Cancel k d (P b , z) → Section u → T.∥ Sections ∥₁
      lift h s = T.rec T.squash₁ (λ { (v , t) → read v t })
        (Q.Ker-B→fib⊂Im-A→B d i (subst (Cancel k d) identify h _ (sym (homPresℤ· δ i (pos k))
          ∙ Q.Im-A→B⊂Ker-B→fib d _ T.∣ ST.∣ fst (section u s) ∣₂ ,
            cong ST.∣_∣₂ (snd (section u s)) ∙ sym (pinchMultiple-class (suc d) k (idfun∙ S)) ∣₁)))

      trivial : Cancel k d (P b , z) → ((x : typ S) → P (fst u x) ≃ P b) → T.∥ Sections ∥₁
      trivial h a = lift h (choose a)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevel)
open import Cubical.Homotopy.Connected using (module elim; isConnectedFun)
open import Cubical.Functions.Surjection using (isSurjection)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism using (Iso)
open import HigherStems.ScalarComposition using (degree; source-degree)
open LiftDegree using (module At)
open import CoprimeLoops using (Cancel)
open import LoopDetection using (Killed)

module Center {X Y : Pointed₀} (a : isHomogeneous X) (b : isHomogeneous Y) (f : typ X → typ Y) where
  private
    M : (x : typ X) → ((typ X , x) →∙ (typ Y , f x)) ≡ (X →∙ Y)
    M x t = a x (~ t) →∙ b (f x) (~ t)

  translate : typ X → X →∙ Y
  translate x = transport (M x) (f , refl)

  fibre : (x : typ X) → fiber f (f x) ≡ fiber (fst (translate x)) (pt Y)
  fibre x i = fiber (fst (transport-filler (M x) (f , refl) i)) (pt (b (f x) (~ i)))

module On (d k : ℕ) {Y : Pointed₀} (a : isHomogeneous (S₊∙ (suc (suc d)))) (b : isHomogeneous Y)
    (f : typ (S₊∙ (suc (suc d))) → typ Y) where
  S = S₊∙ (suc (suc d))
  private module C = Center a b f
  x₀ = pt S
  y₀ = f x₀
  u = degree (suc d) k
  Chart = (S →∙ Y ∙)
  Z : Pointed₀
  Z = (S →∙ Y) , C.translate x₀
  A = π'Gr (suc d) Z
  q : S →∙ Z
  q = C.translate , refl
  family : typ Y → Type
  family y = fiber f y

  abstract
    trivial : Killed k (π'Gr (suc d) Chart) →
      T.∥ ((x : typ S) → family (f (fst u x)) ≡ family y₀) ∥₁
    trivial h = T.map (λ p x → C.fibre (fst u x)
      ∙ cong (λ m → fiber (fst m) (pt Y)) (λ t → fst (p t) x) ∙ sym (C.fibre x₀))
      (Iso.fun ST.PathIdTrunc₀Iso e)
      where
      eq : Chart ≡ Z
      eq = isHomogeneous→∙ b (C.translate x₀)
      e : ST.∣ q ∘∙ u ∣₂ ≡ ST.∣ const∙ S Z ∣₂
      e = source-degree (suc d) k q ∙ subst (λ W → Killed k (π'Gr (suc d) W)) eq h ST.∣ q ∣₂

    extend : Killed k (π'Gr (suc d) Chart) → (R : Type → Type)
      → (z : R (family y₀)) → Cancel k d (R (family y₀) , z)
      → T.∥ Σ[ s ∈ ((x : typ S) → R (family (f x))) ] s x₀ ≡ z ∥₁
    extend h R z e = T.rec T.squash₁ (λ p → At.trivial d k (λ x → R (family (f x))) z e
      (λ x → pathToEquiv (cong R (p x)))) (trivial h)

  abstract
    evaluate : Killed k (π'Gr (suc d) Chart) → isConnectedFun 4 f → (R : Type → Type)
      → ((y : typ Y) → isOfHLevel 4 (R (family y))) → (t : typ Y) → y₀ ≡ t
      → ((z : R (family t)) → Cancel k d (R (family t) , z))
      → isSurjection (λ (s : (y : typ Y) → R (family y)) → s t)
    evaluate h c R u' t p = subst Goal p first
      where
      P : typ Y → Type
      P y = R (family y)
      e : ((y : typ Y) → P y) ≃ ((x : typ S) → P (f x))
      e = (λ s x → s (f x)) , elim.isEquivPrecompose f 4 (λ y → P y , u' y) c
      Goal : typ Y → Type
      Goal y = ((z : P y) → Cancel k d (P y , z)) → isSurjection (λ (s : (w : typ Y) → P w) → s y)
      first : Goal y₀
      first gate z = T.map (λ { (v , q) → invEq e v , (λ i → secEq e v i x₀) ∙ q })
        (extend h R z (gate z))
