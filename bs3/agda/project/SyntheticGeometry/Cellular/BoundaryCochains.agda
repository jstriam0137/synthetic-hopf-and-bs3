{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.BoundaryCochains where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substEquiv)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPath→Square; Square→compPath)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.HomotopyDimension as D

private
  variable
    ℓI ℓCell ℓQ ℓE ℓV ℓD ℓZ : Level

module IndexedPushout (I : Type ℓI) (E V D : I → Type ℓCell)
  (f : (t : I) → E t → V t) (g : (t : I) → E t → D t) where
  left : Σ I E → Σ I V
  left (t , e) = t , f t e
  right : Σ I E → Σ I D
  right (t , e) = t , g t e

  flatten : (Σ[ t ∈ I ] P.Pushout (f t) (g t)) ≃ P.Pushout left right
  flatten = isoToEquiv isom
    where
    forward : (Σ[ t ∈ I ] P.Pushout (f t) (g t)) → P.Pushout left right
    forward (t , P.inl v) = P.inl (t , v)
    forward (t , P.inr d) = P.inr (t , d)
    forward (t , P.push e i) = P.push (t , e) i
    backward : P.Pushout left right → Σ[ t ∈ I ] P.Pushout (f t) (g t)
    backward (P.inl (t , v)) = t , P.inl v
    backward (P.inr (t , d)) = t , P.inr d
    backward (P.push (t , e) i) = t , P.push e i
    isom : Iso (Σ[ t ∈ I ] P.Pushout (f t) (g t)) (P.Pushout left right)
    Iso.fun isom = forward
    Iso.inv isom = backward
    Iso.sec isom (P.inl _) = refl
    Iso.sec isom (P.inr _) = refl
    Iso.sec isom (P.push _ _) = refl
    Iso.ret isom (_ , P.inl _) = refl
    Iso.ret isom (_ , P.inr _) = refl
    Iso.ret isom (_ , P.push _ _) = refl

module Family (I : Type ℓI) (E V D : I → Type ℓCell)
  (f : (t : I) → E t → V t) (g : (t : I) → E t → D t)
  (Q : (t : I) → P.Pushout (f t) (g t) → Type ℓQ) where
  Vertices = Σ[ t ∈ I ] Σ[ v ∈ V t ] Q t (P.inl v)
  Disks = Σ[ t ∈ I ] Σ[ d ∈ D t ] Q t (P.inr d)
  Boundary = Σ[ t ∈ I ] Σ[ e ∈ E t ] Q t (P.inl (f t e))
  RightBoundary = Σ[ t ∈ I ] Σ[ e ∈ E t ] Q t (P.inr (g t e))

  source : Boundary → Vertices
  source (t , e , q) = t , f t e , q
  target : Boundary → Disks
  target (t , e , q) = t , g t e , subst (Q t) (P.push e) q

  change-side : Boundary ≃ RightBoundary
  change-side = Σ-cong-equiv-snd λ t → Σ-cong-equiv-snd λ e → substEquiv (Q t) (P.push e)

  module Collect = IndexedPushout I
    (λ t → Σ[ e ∈ E t ] Q t (P.inl (f t e)))
    (λ t → Σ[ v ∈ V t ] Q t (P.inl v))
    (λ t → Σ[ d ∈ D t ] Q t (P.inr d))
    (λ t → P.PushoutΣL (f t) (g t) (Q t))
    (λ t → P.PushoutΣR (f t) (g t) (Q t))

  total-chart : (Σ[ t ∈ I ] Σ[ x ∈ P.Pushout (f t) (g t) ] Q t x)
    ≃ P.Pushout source target
  total-chart = compEquiv
    (Σ-cong-equiv-snd λ t → P.ΣPushout≃PushoutΣ (f t) (g t) (Q t)) Collect.flatten

module Normal {E : Type ℓE} {V : Type ℓV} {D : Type ℓD}
  (f : E → V) (g : E → D) (Z : Pointed ℓZ) where
  Loops = pt Z ≡ pt Z
  cocycle : (E → Loops) → P.Pushout f g → typ Z
  cocycle k (P.inl v) = pt Z
  cocycle k (P.inr d) = pt Z
  cocycle k (P.push e i) = k e i

  normalize :
    ((h : V → typ Z) → PT.∥ ((λ _ → pt Z) ≡ h) ∥₁)
    → ((h : D → typ Z) → PT.∥ ((λ _ → pt Z) ≡ h) ∥₁)
    → (h : P.Pushout f g → typ Z)
    → PT.∥ (Σ[ k ∈ (E → Loops) ] cocycle k ≡ h) ∥₁
  normalize lc rc h = PT.rec PT.squash₁
    (λ pl → PT.map (build pl) (rc (λ d → h (P.inr d))))
    (lc (λ v → h (P.inl v)))
    where
    build : ((λ _ → pt Z) ≡ (λ v → h (P.inl v)))
      → ((λ _ → pt Z) ≡ (λ d → h (P.inr d)))
      → Σ[ k ∈ (E → Loops) ] cocycle k ≡ h
    build pl pr = k , funExt homotopy
      where
      p : (v : V) → pt Z ≡ h (P.inl v)
      p v i = pl i v
      q : (d : D) → pt Z ≡ h (P.inr d)
      q d i = pr i d
      cross : (e : E) → h (P.inl (f e)) ≡ h (P.inr (g e))
      cross e = cong h (P.push e)
      k : E → Loops
      k e = (p (f e) ∙ cross e) ∙ sym (q (g e))
      face : (e : E) → k e ∙ q (g e) ≡ p (f e) ∙ cross e
      face e = sym (assoc (p (f e) ∙ cross e) (sym (q (g e))) (q (g e)))
        ∙ cong ((p (f e) ∙ cross e) ∙_) (lCancel (q (g e)))
        ∙ sym (rUnit _)
      homotopy : (x : P.Pushout f g) → cocycle k x ≡ h x
      homotopy (P.inl v) = p v
      homotopy (P.inr d) = q d
      homotopy (P.push e i) = compPath→Square (face e) i

  Gauge : (k h : E → Loops) → Type _
  Gauge k h = Σ[ u ∈ (V → Loops) ] Σ[ v ∈ (D → Loops) ]
    ((e : E) → k e ∙ v (g e) ≡ u (f e) ∙ h e)

  gauge-path : (k h : E → Loops) → Gauge k h → cocycle k ≡ cocycle h
  gauge-path k h (u , v , c) = funExt homotopy
    where
    homotopy : (x : P.Pushout f g) → cocycle k x ≡ cocycle h x
    homotopy (P.inl x) = u x
    homotopy (P.inr x) = v x
    homotopy (P.push e i) = compPath→Square (c e) i

  path-gauge : (k h : E → Loops) → cocycle k ≡ cocycle h → Gauge k h
  path-gauge k h p = (λ v j → p j (P.inl v)) , (λ d j → p j (P.inr d)) ,
    (λ e → Square→compPath (λ i j → p j (P.push e i)))

dimension-null : {X : Type ℓV} (d : ℕ) → D.Dimension ℓZ d X
  → (Z : Pointed ℓZ) → isConnected (suc (suc d)) (typ Z)
  → (k : X → typ Z) → PT.∥ ((λ _ → pt Z) ≡ k) ∥₁
dimension-null dimN dim Z con k = PT.map funExt
  (dim (λ x → pt Z ≡ k x) (λ x → isConnectedPath (suc dimN) con (pt Z) (k x)))
