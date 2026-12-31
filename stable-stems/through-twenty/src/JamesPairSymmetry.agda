{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module JamesPairSymmetry where

-- For any normalized pair on S², reflecting both inputs leaves its
-- value unchanged. Transport along the reflection acts on every James
-- word at once, including all paths deleting basepoint letters.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (ua-unglue; ua-gluePathExt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; invSphere; invSphere²; sphereConnected)
open import Cubical.HITs.Susp using (north; merid; Susp∙; suspFun; suspFunIdFun)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.James.LoopSuspEquiv as Loop
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import SyntheticGeometry.Cellular.HomotopyDimension using (sphere)
open import SyntheticGeometry.BS3.SuspensionInversion using (module Based)
open import SelectedJamesPairs using (Connected; sections)
import OrderedJamesPairs as Pairs

private
  S = S₊ 2
  X = S₊∙ 2
  Y = S₊∙ 5
  Z = Ω Y

Axis : (A : Pointed₀) → (typ A → typ Z) → Type₀
Axis A f = (a : typ A) → f a ≡ refl

evaluate : (A : Pointed₀) → isConnected 2 (typ A) → (b : typ A → typ A → typ Z) →
  Axis A (λ x → b x (pt A)) → Axis A (b (pt A)) →
  typ (Ω (Susp∙ (typ A))) → typ Z
evaluate A c b r l u = H.all-pairs (fst (Loop.ΩΣ≃J A c) u)
  where module H = Pairs.Pairs A Y b r l

reflection : S₊ 3 → S₊ 3
reflection = suspFun (invSphere {2})

module On (p : S → S → typ Z) (r : Axis X (λ x → p x (pt X))) (l : Axis X (p (pt X))) where
  private
    e : S ≃ S
    e = isoToEquiv (iso invSphere invSphere (invSphere² 2) (invSphere² 2))

    line : X ≡ X
    line = ua∙ e (sym (merid (ptSn 1)))

    c = isConnectedSubtr 2 1 (sphereConnected 2)
    along : PathP (λ i → isConnected 2 (typ (line i))) c c
    along = isProp→PathP (λ _ → isPropIsContr) _ _

    twice : (x y : S) → p (invSphere x) (invSphere y) ≡ p x y
    twice x y = Based.suspension-inversion (ptSn 1) (pt Y) (λ t → p t (invSphere y))
      (l (invSphere y)) x ∙ cong sym (Based.suspension-inversion (ptSn 1) (pt Y) (p x) (r x) y)

    pairs : PathP (λ i → typ (line i) → typ (line i) → typ Z) p p
    pairs = sym (funExt λ x → funExt (twice x))
      ◁ (λ i x y → p (ua-unglue e i x) (ua-unglue e i y))

    axis : (f : S → typ Z) → Connected (Axis X f)
    axis f = sections (sphere 2) (λ x → f x ≡ refl)
      (λ _ → isConnectedPath 4 (isConnectedPath 5 (sphereConnected 5) _ _) _ _)

    carry : {f : S → typ Z} (a : Axis X f) (P : PathP (λ _ → Type₀) (Axis X f) (Axis X f)) →
      T.∥ PathP (λ i → P i) a a ∥₁
    carry {f} a P = T.map toPathP (snd (axis f) (transport P a) a)

    R : Axis X (λ x → p x (pt X)) ≡ Axis X (λ x → p x (pt X))
    R i = Axis (line i) (λ x → pairs i x (pt (line i)))
    L : Axis X (p (pt X)) ≡ Axis X (p (pt X))
    L i = Axis (line i) (pairs i (pt (line i)))

    read = evaluate X c p r l
    loops : (a : typ (Ω (S₊∙ 3))) →
      PathP (λ i → typ (Ω (Susp∙ (typ (line i))))) a (cong reflection a)
    loops a = (λ i j → suspFunIdFun (~ i) (a j)) ◁
      (λ i → cong (suspFun (ua-gluePathExt e i)) a)

  abstract
    invariant : T.∥ ((a : typ (Ω (S₊∙ 3))) → read a ≡ read (cong reflection a)) ∥₁
    invariant = T.map2 (λ r' l' a i → evaluate (line i) (along i) (pairs i)
      (r' i) (l' i) (loops a i)) (carry r R) (carry l L)
