{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedPlane where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed using (Pointed; typ; pt; _≃∙_)
open import Cubical.Foundations.Transport using (substEquiv)
open import Cubical.Data.Sigma using (_×_; Σ-syntax)
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.HopfPlaneAssociativity as Assoc
import ProjectiveAttachingPath as Cell

private
  module Change {ℓ ℓ' ℓ'' : Level} {A : Type ℓ} {T : Type ℓ''} (F : A → Type ℓ')
    {a b : A} (p : a ≡ b) where

    forward : (u : T ≃ F a) →
      PathP (λ i → T ≃ F (p i)) u (compEquiv u (substEquiv F p))
    forward u = equivPathP (λ i x → subst-filler F p (fst u x) i)

    back : (u : T ≃ F b) →
      PathP (λ i → T ≃ F (p i)) (compEquiv u (substEquiv F (sym p))) u
    back u = equivPathP (λ i x → subst-filler F (sym p) (fst u x) (~ i))

    out : (u : F b ≃ T) →
      PathP (λ i → F (p i) ≃ T) (compEquiv (substEquiv F p) u) u
    out = J (λ b' p' → (u : F b' ≃ T) →
      PathP (λ i → F (p' i) ≃ T) (compEquiv (substEquiv F p') u) u)
      (λ u → equivEq (funExt (λ x → cong (fst u) (transportRefl x)))) p

module On {ℓ ℓB : Level} (X : Pointed ℓ) (B : Pointed ℓB)
  (e : X ≃∙ Ω B)
  (m : typ X → typ X → typ X)
  (l : (x : typ X) → m (pt X) x ≡ x)
  (r : (x : typ X) → m x (pt X) ≡ x)
  (c : isConnected 2 (typ X))
  (law : (x y : typ X) → fst (fst e) (m x y) ≡ fst (fst e) x ∙ fst (fst e) y) where

  module CellData = Cell.On X B e m l r c law
  open CellData using (module M; module C)
  module A = Assoc.Construction X m l r c

  -- Keep the equivalences themselves. A path between the underlying
  -- families need not identify the charts extracted from them.
  Marked : Type (ℓ-max ℓ (ℓ-suc ℓB))
  Marked = Σ[ F ∈ (M.Plane → Type ℓB) ]
    (((b : S.Susp (typ X)) → M.H.Family b ≃ F (P.inr b)) × (F (P.inl tt) ≃ typ X))

  projective clutching : Marked
  projective = M.bundle , M.extends , M.vertex-chart
  clutching = C.extension , C.fiber-coordinate , invEquiv (fst e)

  private
    middle : M.Plane → typ B
    middle (P.inl tt) = pt B
    middle (P.inr b) = fst (fst M.L.line b)
    middle (P.push (b , x) i) = fst (M.line-fiber b) x i

    common : Marked
    common = (λ z → pt B ≡ middle z) , M.line-fiber , invEquiv (fst e)

    adjust : (b : S.Susp (typ X)) → C.classifier b ≡ fst (fst M.L.line b)
    adjust b = M.classifier-agreement b ∙ sym (M.L.over b)

    from-clutch : (z : M.Plane) → C.extended-classifier z ≡ middle z
    from-clutch (P.inl tt) = refl
    from-clutch (P.inr b) = adjust b
    from-clutch (P.push (b , x) j) i =
      toPathP {A = λ k → pt B ≡ adjust b k}
        {x = C.read b x} {y = fst (M.line-fiber b) x} refl i j

    from-plane : (z : M.Plane) → CellData.classifier z ≡ middle z
    from-plane (P.inl tt) = cong fst M.on-vertex
    from-plane (P.inr b) = cong fst (M.on-line b)
    from-plane (P.push (b , x) j) i = CellData.attaching-square b x i j

    marked-clutch : clutching ≡ common
    marked-clutch i .fst z = pt B ≡ from-clutch z i
    marked-clutch i .snd .fst b =
      Change.forward (λ z → pt B ≡ z) (adjust b) (C.fiber-coordinate b) i
    marked-clutch i .snd .snd = invEquiv (fst e)

    marked-plane : projective ≡ common
    marked-plane i .fst z = pt B ≡ from-plane z i
    marked-plane i .snd .fst b =
      Change.back (M.Q.principal 2) (M.on-line b) (M.line-fiber b) i
    marked-plane i .snd .snd =
      Change.out (M.Q.principal 2) M.on-vertex (invEquiv (fst e)) i

  charts : Marked → A.Charts
  charts (F , line , vertex) = A.Extension.charts F line vertex

  abstract
    marked-path : projective ≡ clutching
    marked-path = marked-plane ∙ sym marked-clutch

    chart-path : M.plane-charts ≡ C.plane-charts
    chart-path = cong charts marked-path

    associator-path : M.plane-associator ≡ C.plane-associator
    associator-path = cong A.FromCharts.associator chart-path
