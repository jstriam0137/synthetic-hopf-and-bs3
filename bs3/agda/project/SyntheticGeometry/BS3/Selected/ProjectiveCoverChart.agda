{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.ProjectiveCoverChart where

-- Hemisphere coordinates on the same literal projective-plane fiber.
-- The global pinch-style sphere coordinate is retained by an explicit
-- equivalence/readback; the selected poles and deck path stay visible.
open import Cubical.Foundations.Prelude hiding (Square)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; not; notEquiv)
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Susp as S
import Cubical.HITs.Join as J
import Cubical.HITs.S1 as C
import SyntheticGeometry.BS3.Polar.JoinMaps as JM
open import SyntheticGeometry.BS3.ProjectivePlane
open import SyntheticGeometry.BS3.Polar.PlaneCofiber using (Square)
open import SyntheticGeometry.BS3.Polar.PlaneDoubleCofiber using (square-circle)
open import SyntheticGeometry.BS3.Selected.ProjectiveMonodromy using (bool-half-turn)

Q : Type₀
Q = Square two-point-origin

private
  suspend : {A : Type₀} → S.Susp A → J.join Bool A
  suspend S.north = J.inl true
  suspend S.south = J.inl false
  suspend (S.merid a i) = (J.push true a ∙ sym (J.push false a)) i
  suspend-equiv : {A : Type₀} → S.Susp A ≃ J.join Bool A
  suspend-equiv {A} = suspend , subst isEquiv (funExt comparison) (standard .snd)
    where
    standard : S.Susp A ≃ J.join Bool A
    standard = compEquiv S.Susp≃joinBool (isoToEquiv J.join-comm)
    comparison : (z : S.Susp A) → standard .fst z ≡ suspend z
    comparison S.north = refl
    comparison S.south = refl
    comparison (S.merid a i) j =
      cong-∙ (Iso.fun J.join-comm) (sym (J.push a true)) (J.push a false) j i

chart : S₊ 2 ≃ plane-family two-point-origin
chart = compEquiv (isoToEquiv (S.congSuspIso (equivToIso square-circle))) suspend-equiv

coordinate : S₊∙ 2 ≃∙ S₊∙ 2
coordinate = compEquiv chart origin-fiber-sphere , refl

fiber-inclusion : plane-family two-point-origin → Plane
fiber-inclusion z = two-point-origin , z

cover : S₊ 2 → Plane
cover z = fiber-inclusion (chart .fst z)

cover-readback : (z : S₊ 2) → axis-sphere-to-plane (coordinate .fst .fst z) ≡ cover z
cover-readback z = cong fiber-inclusion (retEq origin-fiber-sphere (chart .fst z))

antipode : plane-family two-point-origin → plane-family two-point-origin
antipode = J.join→ not (J.join→ not not)

private
  loop : two-point-origin ≡ two-point-origin
  loop = Σ≡Prop (λ _ → PT.squash₁) (ua notEquiv)
  labels-along : (z : Q) → PathP (λ i → J.join (ua notEquiv i) (ua notEquiv i)) z (J.join→ not not z)
  labels-along (J.inl b) i = J.inl (ua-gluePath notEquiv {x = b} refl i)
  labels-along (J.inr b) i = J.inr (ua-gluePath notEquiv {x = b} refl i)
  labels-along (J.push a b j) i =
    J.push (ua-gluePath notEquiv {x = a} refl i) (ua-gluePath notEquiv {x = b} refl i) j
  triple-along : (z : plane-family two-point-origin) → PathP (λ i → plane-family (loop i)) z (antipode z)
  triple-along (J.inl b) i = J.inl (ua-gluePath notEquiv {x = b} refl i)
  triple-along (J.inr q) i = J.inr (labels-along q i)
  triple-along (J.push b q j) i = J.push (ua-gluePath notEquiv {x = b} refl i) (labels-along q i) j

fiber-deck : (z : plane-family two-point-origin)
  → Path Plane (two-point-origin , z) (two-point-origin , antipode z)
fiber-deck z = ΣPathP (loop , triple-along z)

private
  outer-flip : J.join Bool Q → J.join Bool Q
  outer-flip = J.join→ not (idfun Q)
  outer-chart : (z : S₊ 2) → outer-flip (chart .fst z) ≡ chart .fst (S.invSusp z)
  outer-chart S.north = refl
  outer-chart S.south = refl
  outer-chart (S.merid c i) j =
    (cong-∙ outer-flip (J.push true (square-circle .fst c)) (sym (J.push false (square-circle .fst c)))
      ∙ sym (symDistr (J.push true (square-circle .fst c)) (sym (J.push false (square-circle .fst c))))) j i

antipode-chart : (z : S₊ 2) → antipode (chart .fst z) ≡ chart .fst (S.invSusp z)
antipode-chart z = JM.map-homotopy (λ _ → refl) bool-half-turn (chart .fst z) ∙ outer-chart z

deck : (z : S₊ 2) → cover z ≡ cover (S.invSusp z)
deck z = fiber-deck (chart .fst z) ∙ cong fiber-inclusion (antipode-chart z)

north : chart .fst S.north ≡ J.inl true
north = refl
south : chart .fst S.south ≡ J.inl false
south = refl
