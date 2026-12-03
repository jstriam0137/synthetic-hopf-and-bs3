{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.RelativeJoinLeftBoundary where

-- The boundary in the first input of the universal suspended relative
-- product. The comparison takes place in the full fiber of the smash
-- pushout attachment, retaining its specified ambient nullhomotopy.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.HITs.Susp.Base using (Susp∙; merid)
open import Cubical.HITs.Susp.Properties using (fromSusp→toΩ)
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.Pushout.Base as PO
import Cubical.HITs.Join.Base as Join
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Serre.LoopPairingNaturality as Loop
import HopfInvariantOne.Serre.SmashRelativeJoin as Relative
import HopfInvariantOne.Serre.JoinBoundaryInsertion as Insertion
import HopfInvariantOne.Serre.JoinSquareWord as W

module Construction {ℓ : Level} (X Y : Pointed ℓ) {A B : Type ℓ}
  (f : typ X → A) (g : typ Y → B) where
  module J = Relative.Construction X Y f g
  F = J.FiberF
  G = J.FiberG
  Z = fiber∙ J.attachment
  F₀ = pt F
  G₀ = pt G
  a₀ = f (pt X)
  b₀ = g (pt Y)

  axis : (a : A) → Path (typ J.Ambient) (PO.inr (a , b₀)) (pt J.Ambient)
  axis a = sym (PO.push (PO.inl a))

  to-base : (a : A) → J.fiber-at a b₀ → J.fiber-at a₀ b₀
  to-base a (z , q) = z , q ∙ (axis a ∙ sym (axis a₀))
  to-base-is-id : (w : J.fiber-at a₀ b₀) → to-base a₀ w ≡ w
  to-base-is-id (z , q) = ΣPathP (refl ,
    cong (q ∙_) (rCancel (axis a₀)) ∙ sym (rUnit q))

  rebase : (a : A) → J.fiber-at a b₀ → typ Z
  rebase a w = J.Rebase.on-fiber .fst (to-base a w)
  vertex-L : (a : A) → a₀ ≡ a → typ Z
  vertex-L a p = rebase a (J.left-point a b₀ (pt X , p))
  vertex-R : A → typ G → typ Z
  vertex-R a y = rebase a (J.right-point a b₀ y)
  edge : (a : A) (p : a₀ ≡ a) (y : typ G) → vertex-L a p ≡ vertex-R a y
  edge a p y = cong (rebase a) (J.join-glue (pt X) (y .fst) a p b₀ (y .snd))

  module I = Insertion.Moving a₀ G₀ vertex-L vertex-R edge using (module At)
  raw : typ (Join.join∙ F G) → typ Z
  raw z = rebase a₀ (J.join-to-rebased-fiber .fst z)
  raw-compute : (z : typ (Join.join∙ F G)) → raw z ≡ J.join-to-relative .fst z
  raw-compute z = cong (J.Rebase.on-fiber .fst)
    (to-base-is-id (J.join-to-rebased-fiber .fst z))
  c : raw (Join.inl F₀) ≡ pt Z
  c = raw-compute (pt (Join.join∙ F G)) ∙ J.join-to-relative .snd
  normalized-join : Join.join∙ F G →∙ Z
  normalized-join = raw , c
  normalized-correct : normalized-join ≡ J.join-to-relative
  normalized-correct = ΣPathP (funExt raw-compute ,
    λ i → compPath-filler' (raw-compute (pt (Join.join∙ F G))) (J.join-to-relative .snd) (~ i))
  susp : Susp∙ (F ⋀ G) →∙ Z
  susp = normalized-join ∘∙ ≃∙map J.suspension-smash-join
  adjoint : F ⋀∙ G →∙ Ω Z
  adjoint = fromSusp→toΩ susp
  adjoint-correct : adjoint ≡ fromSusp→toΩ J.suspension-smash-to-relative
  adjoint-correct = cong (λ h → fromSusp→toΩ {A = F ⋀∙ G} {B = Z} (h ∘∙ ≃∙map J.suspension-smash-join)) normalized-correct

  base-raw : J.fiber-at a₀ b₀
  base-raw = PO.inr (pt (J.A∙ ⋀∙ Y)) , sym (axis a₀)
  constant-raw : (a : A) → to-base a (J.right-point a b₀ G₀) ≡ base-raw
  constant-raw a = ΣPathP (refl , sym (lUnit (axis a ∙ sym (axis a₀))))
    ∙ (λ i → PO.inr (PO.push (PO.inl a) (~ i)) ,
      compPath-filler' (axis a) (sym (axis a₀)) (~ i))
  constant-base : (a : A) → vertex-R a G₀ ≡ J.Rebase.on-fiber .fst base-raw
  constant-base a = cong (J.Rebase.on-fiber .fst) (constant-raw a)

  right-null : (y : typ G) → vertex-R a₀ y ≡ pt Z
  right-null y = sym (edge a₀ refl y) ∙ c
  left-null : (a : A) → vertex-R a G₀ ≡ pt Z
  left-null a = (constant-base a ∙ sym (constant-base a₀)) ∙ right-null G₀
  null-agreement : left-null a₀ ≡ right-null G₀
  null-agreement = cong (_∙ right-null G₀) (rCancel (constant-base a₀))
    ∙ sym (lUnit (right-null G₀))

  -- This one-relative-input product is an actual pointed smash map.
  -- Its underlying second-vertex family is literal, with both axes and
  -- their overlap fixed. The asymmetric formulas are useful because
  -- looping the first input must retain the initial vertex adjustment.
  curried : J.A∙ →∙ (G →∙ Z ∙)
  curried .fst a = vertex-R a , left-null a
  curried .snd i .fst y = right-null y i
  curried .snd i .snd = subst (λ q → PathP (λ i → right-null G₀ i ≡ pt Z) q refl)
    (sym null-agreement) (λ i j → right-null G₀ (i ∨ j)) i
  mixed : J.A∙ ⋀∙ G →∙ Z
  mixed = Smash.uncurry curried

  module On (p : a₀ ≡ a₀) (y : typ G) where
    x : typ F
    x = pt X , p
    input : F ⋀ G
    input = PO.inr (x , y)
    four : adjoint .fst input
      ≡ W.word c (edge a₀ refl G₀) (edge a₀ p G₀) (edge a₀ p y) (edge a₀ refl y)
    four = cong (λ t → sym (susp .snd) ∙∙ t ∙∙ susp .snd)
      (cong-∙ (susp .fst) (merid input) (sym (merid (pt (F ⋀∙ G))))
        ∙ cong (_∙ edge a₀ refl G₀)
          (cong-∙∙ raw (sym (Join.push x G₀)) (Join.push x y) (sym (Join.push F₀ y))))
    monodromy : adjoint .fst input ≡ sym (right-null y)
      ∙∙ cong (λ a → vertex-R a y) p ∙∙ right-null y
    monodromy = four ∙ I.At.formula c p y
      (Insertion.null-family-loop (λ a → vertex-R a G₀) constant-base p)
    loop-compute : Loop.loop-first mixed .fst (PO.inr (p , y))
      ≡ sym (right-null y) ∙∙ cong (λ a → vertex-R a y) p ∙∙ right-null y
    loop-compute = cong (λ q → Loop.loop-curried q .fst p .fst y)
        (Iso.ret (Smash.adjunctionIso J.A∙ G Z) curried)
      ∙ cong-∙∙ (λ h → h .fst y) (sym (curried .snd)) (cong (curried .fst) p) (curried .snd)

    actual-compute : fromSusp→toΩ J.suspension-smash-to-relative .fst
        (PO.inr (Fiber.boundary J.f∙ .fst p , y))
      ≡ Loop.loop-first mixed .fst (PO.inr (p , y))
    actual-compute = sym (cong (λ h → h .fst (PO.inr (Fiber.boundary J.f∙ .fst p , y))) adjoint-correct)
      ∙ cong (λ q → adjoint .fst (PO.inr ((pt X , q) , y))) (sym (lUnit p))
      ∙ monodromy ∙ sym loop-compute

  abstract
    first-boundary : fromSusp→toΩ J.suspension-smash-to-relative
        ∘∙ (Fiber.boundary J.f∙ ⋀→∙ idfun∙ G) ≡ Loop.loop-first mixed
    first-boundary = ⋀→∙Homogeneous≡ (isHomogeneousPath (typ Z) refl) On.actual-compute
