{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProjectiveAttachingPath where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Pointed using (Pointed; typ; pt; _≃∙_)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Path using (PathP≡doubleCompPathˡ)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Join as Join
import Cubical.HITs.Susp as S
import SyntheticGeometry.PathProjective as PP
import SyntheticGeometry.BS3.ClutchingIntoProjectivePlane as Plane
import SyntheticGeometry.BS3.HopfPlaneClutching as Clutch

-- In the successive projective attachment, the path from the cone
-- vertex to the line remembers the entire element of the path torsor.
module Successor {ℓ : Level} (B : Type ℓ) (b₀ : B) (n : ℕ) where
  module Q = PP.Projective B b₀
  e = Q.Successor.successor n
  cone = P.Pushout (Q.projection n) (λ _ → tt)
  classify : cone → B
  classify v = fst (invEq e v)

  vertex : Q.HP (suc n)
  vertex = b₀ , Join.inr refl

  left = cong fst (retEq e vertex)
  right : (z : Q.HP n) → classify (P.inl z) ≡ fst z
  right z = cong fst (retEq e (Q.inclusion n z))

  edge : (z : Q.HP n) → Q.principal n z → classify (P.inr tt) ≡ classify (P.inl z)
  edge z p = cong classify (sym (P.push (z , p)))

  private
    base : (u : Q.coordinates n b₀) → Square (edge (b₀ , u) refl) refl left (right (b₀ , u))
    base u = subst (λ q → Square (cong classify (sym q)) refl left (right (b₀ , u)))
      (sym (rUnit (P.push ((b₀ , u) , refl))))
      (λ i j → fst (retEq e (b₀ , Join.push u refl (~ j)) i))

  abstract
    square : (z : Q.HP n) (p : Q.principal n z) → Square (edge z p) p left (right z)
    square (b , u) p = J (λ b' p' → (u' : Q.coordinates n b') →
      Square (edge (b' , u') p') p' left (right (b' , u'))) base p u

module On {ℓ ℓB : Level} (X : Pointed ℓ) (B : Pointed ℓB)
  (e : X ≃∙ Ω B)
  (m : typ X → typ X → typ X)
  (l : (x : typ X) → m (pt X) x ≡ x)
  (r : (x : typ X) → m x (pt X) ≡ x)
  (c : isConnected 2 (typ X))
  (law : (x y : typ X) → fst (fst e) (m x y) ≡ fst (fst e) x ∙ fst (fst e) y) where
  module M = Plane.Construction X B e m l r c law
  module C = Clutch.Construction X B e m l r c law
  module T = Successor (typ B) (pt B) 1
  classifier : M.Plane → typ B
  classifier z = fst (fst M.map-to-plane z)

  private
    reverse = fst (P.symPushout (λ _ → tt) (M.Q.projection 1))

  abstract
    attaching-square : (b : S.Susp (typ X)) (x : M.H.Family b) →
      Square (cong classifier (P.push (b , x))) (fst (M.line-fiber b) x)
        (cong fst M.on-vertex) (cong fst (M.on-line b))
    attaching-square b x =
      subst (λ q → Square (cong (λ z → T.classify (reverse z)) q) (fst (M.line-fiber b) x)
        (cong fst M.on-vertex) (cong fst (M.on-line b)))
        (rUnit (P.push (fst M.total (b , x))))
        (T.square (fst M.L.line b) (fst (M.line-fiber b) x))

    attaching-path : (b : S.Susp (typ X)) (x : M.H.Family b) →
      sym (cong fst M.on-vertex) ∙∙ cong classifier (P.push (b , x)) ∙∙ cong fst (M.on-line b)
      ≡ fst (M.line-fiber b) x
    attaching-path b x = transport (PathP≡doubleCompPathˡ (cong fst M.on-vertex)
      (cong classifier (P.push (b , x))) (fst (M.line-fiber b) x) (cong fst (M.on-line b)))
      (attaching-square b x)

  -- Compare the two classifiers over the entire pushout, retaining
  -- the chosen change of coordinates on the line.
  private
    middle : M.Plane → typ B
    middle (P.inl tt) = pt B
    middle (P.inr b) = fst (fst M.L.line b)
    middle (P.push (b , x) i) = fst (M.line-fiber b) x i

    adjust : (b : S.Susp (typ X)) → C.classifier b ≡ fst (fst M.L.line b)
    adjust b = M.classifier-agreement b ∙ sym (M.L.over b)

    from-clutch : (z : M.Plane) → C.extended-classifier z ≡ middle z
    from-clutch (P.inl tt) = refl
    from-clutch (P.inr b) = adjust b
    from-clutch (P.push (b , x) j) i =
      toPathP {A = λ k → pt B ≡ adjust b k}
        {x = C.read b x} {y = fst (M.line-fiber b) x} refl i j

    from-plane : (z : M.Plane) → classifier z ≡ middle z
    from-plane (P.inl tt) = cong fst M.on-vertex
    from-plane (P.inr b) = cong fst (M.on-line b)
    from-plane (P.push (b , x) j) i = attaching-square b x i j

  abstract
    classifier-path : classifier ≡ C.extended-classifier
    classifier-path = funExt from-plane ∙ sym (funExt from-clutch)

    bundle-path : M.bundle ≡ C.extension
    bundle-path i z = pt B ≡ classifier-path i z
