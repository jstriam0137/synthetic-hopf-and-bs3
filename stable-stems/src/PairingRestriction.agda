{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PairingRestriction where

-- Undo the four meridians of the pairing. A factorization through a
-- suspended self-map in the first slot gives one on the three lines.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Path using (PathP→compPathR∙∙)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn using (S₊; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (IsoSphereMapΩ)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import TensorLift using (sections)
open import ThirdLine using (inclusion)
open import ThirdPairing

private
  S = S₊ 2
  module _ {X : Type₀} {Y : Pointed₀} (d : X → X)
    (f : X → S → typ (Ω Y)) (g : Susp X → S → typ Y)
    (h : (u : Susp X) (y : S) → cone (λ x → f x y) u ≡ g (suspFun d u) y) where

    strip : X → S → typ (Ω Y)
    strip x y = h north y ∙∙ (λ i → g (merid x i) y) ∙∙ sym (h south y)

    strip-law : (x : X) (y : S) → f x y ≡ strip (d x) y
    strip-law x y = PathP→compPathR∙∙ (λ j i → h (merid x i) y j)

  loose : (f : S → S → typ Target) → T.∥ ((x y : S) → f x y ≡ refl) ∥₁
  loose f = Dim.sphere 2 (λ x → (y : S) → f x y ≡ refl)
    (λ x → sections 2 (Dim.sphere 2) 3 (λ y → f x y ≡ refl)
      (λ y → isConnectedSubtr 5 1 (isConnectedPath 6
        (isConnectedPath 7 (isConnectedPath 8 (isConnectedPath 9 (sphereConnected 9) _ _) _ _) _ _)
        (f x y) refl)))

  endpoints : {b : S₊ 5 → typ A} (p q : (v : S₊ 5) → pt A ≡ b v)
    → T.∥ ((v : S₊ 5) → p v ≡ q v) ∥₁
  endpoints {b} p q = Dim.sphere 5 (λ v → p v ≡ q v) λ v →
    isConnectedSubtr 6 1 (isConnectedPath 7
      (isConnectedPath 8 (isConnectedPath 9 (sphereConnected 9) _ _) _ _) (p v) (q v))

  decode : typ ((Ω^ 5) Z) → S → typ Target
  decode u = fst (Iso.inv (IsoSphereMapΩ {A = Target} 2) u)

  recover : (f : S → typ Target) → f (ptSn 2) ≡ refl → (z : S) → f z ≡ decode (read f) z
  recover f p z = rUnit (f z) ∙ cong (λ u → f z ∙ sym u) (sym p)
    ∙ sym (cong (λ u → fst u z) (Iso.ret (IsoSphereMapΩ {A = Target} 2) _))

module At (F : Family) (d : S → S) where
  d₃ = suspFun d
  d₄ = suspFun d₃
  d₅ = suspFun d₄
  module U = On F

  private
    slot : S → S → typ ((Ω^ 5) Z)
    slot x y = U.section (inclusion x) (inclusion y)
    one : S₊ 3 → S → typ ((Ω^ 4) Z)
    one u y = cone (λ x → slot x y) u
    two : S₊ 4 → S → typ ((Ω^ 3) Z)
    two u y = cone (λ x → one x y) u
    three : S₊ 5 → S → typ ((Ω^ 2) Z)
    three u y = cone (λ x → two x y) u

    first : (u : S₊ 5) (y : S) →
      three u y ≡ cong (fst (fst U.bottom u)) (merid y)
    first u y = change u (inclusion y)
      where
      change : (u : S₊ 5) (a : ThirdLine.X) →
        cone (cone (cone (λ x → U.section (inclusion x) a))) u ≡ U.curves (fst outer u) a
      change north a = refl
      change south a = refl
      change (merid north i) a = refl
      change (merid south i) a = refl
      change (merid (merid north j) i) a = refl
      change (merid (merid south j) i) a = refl
      change (merid (merid (merid x k) j) i) a = refl

    Start : Type₀
    Start = Σ[ g ∈ (S₊ 5 → S → typ ((Ω^ 2) Z)) ]
      ((u : S₊ 5) (y : S) → three u y ≡ g (d₅ u) y)

    module Compare (h : S₊ 5 → typ K)
      (eq : (u : S₊ 5) → fst U.bottom u ≡ h (d₅ u)) where
      step : (w : S₊ 3) (u : S₊ 5) → fst (fst U.bottom u) w ≡ fst (h (d₅ u)) w
      step w u = cong (λ f → fst f w) (eq u)
      n : (v : S₊ 5) → pt A ≡ fst (h v) north
      n v = sym (snd (h v))
      s : (v : S₊ 5) → pt A ≡ fst (h v) south
      s v = n v ∙ cong (fst (h v)) (merid (ptSn 2))
      g : S₊ 5 → S → typ ((Ω^ 2) Z)
      g v y = n v ∙∙ cong (fst (h v)) (merid y) ∙∙ sym (s v)

      start : T.∥ Start ∥₁
      start = T.map2 (λ a b → g , λ u y → first u y
          ∙ PathP→compPathR∙∙ (λ j i → step (merid y i) u j)
          ∙ cong₂ (λ p q → p ∙∙ cong (fst (h (d₅ u))) (merid y) ∙∙ sym q) (a u) (b u))
        (endpoints (step north) (λ u → n (d₅ u))) (endpoints (step south) (λ u → s (d₅ u)))

  Factor : Type₀
  Factor = Σ[ v ∈ (Bottom → typ Target) ]
    ((x y z : S) → F (axes (x , y , z)) ≡ v (d x , y , z))

  private
    finish : Start → T.∥ Factor ∥₁
    finish (g , eq) = T.map (λ p → (λ { (x , y , z) → decode (v x y) z }) ,
       λ x y z → recover (λ a → F (axes (x , y , a))) (p x y) z ∙ cong (λ w → decode w z) (law x y))
       (loose (λ x y → F (axes (x , y , ptSn 2))))
      where
      g₂ = strip {Y = (Ω^ 2) Z} d₄ two g eq
      e₂ = strip-law {Y = (Ω^ 2) Z} d₄ two g eq
      g₁ = strip {Y = (Ω^ 3) Z} d₃ one g₂ e₂
      e₁ = strip-law {Y = (Ω^ 3) Z} d₃ one g₂ e₂
      v = strip {Y = (Ω^ 4) Z} d slot g₁ e₁
      law = strip-law {Y = (Ω^ 4) Z} d slot g₁ e₁

  abstract
    unroll : (h : S₊ 5 → typ K) → ((u : S₊ 5) → fst U.bottom u ≡ h (d₅ u)) → T.∥ Factor ∥₁
    unroll h eq = T.rec T.squash₁ finish (Compare.start h eq)
