{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.RelativeJoinRightBoundary where

-- The boundary in the second input of the universal suspended relative
-- product. The comparison takes place in the full fiber of the smash
-- pushout attachment, retaining its specified ambient nullhomotopy.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀∙_; _⋀→∙_; ⋀comm→; ⋀→∙Homogeneous≡)
open import Cubical.HITs.Susp.Base using (Susp∙; merid)
open import Cubical.HITs.Susp.Properties using (fromSusp→toΩ)
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.Pushout.Base as PO
import Cubical.HITs.Join.Base as Join
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Serre.LoopPairingNaturality as Loop
import HopfInvariantOne.Serre.SmashRelativeJoin as Relative
import HopfInvariantOne.Serre.JoinBoundarySecondInsertion as Insertion
open import HopfInvariantOne.Serre.JoinBoundaryInsertion using (null-family-loop)
open import HopfInvariantOne.Serre.LESBoundaryInterchange using (inverse-loop)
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

  axis : (b : B) → Path (typ J.Ambient) (PO.inr (a₀ , b)) (pt J.Ambient)
  axis b = sym (PO.push (PO.inr b))

  to-base : (b : B) → J.fiber-at a₀ b → J.fiber-at a₀ b₀
  to-base b (z , p) = z , p ∙ (axis b ∙ sym (axis b₀))
  to-base-is-id : (w : J.fiber-at a₀ b₀) → to-base b₀ w ≡ w
  to-base-is-id (z , p) = ΣPathP (refl ,
    cong (p ∙_) (rCancel (axis b₀)) ∙ sym (rUnit p))

  rebase : (b : B) → J.fiber-at a₀ b → typ Z
  rebase b w = J.Rebase.on-fiber .fst (to-base b w)
  vertex-L : B → typ F → typ Z
  vertex-L b x = rebase b (J.left-point a₀ b x)
  vertex-R : (b : B) → b₀ ≡ b → typ Z
  vertex-R b q = rebase b (J.right-point a₀ b (pt Y , q))
  edge : (b : B) (q : b₀ ≡ b) (x : typ F) → vertex-L b x ≡ vertex-R b q
  edge b q x = cong (rebase b) (J.join-glue (x .fst) (pt Y) a₀ (x .snd) b q)

  module I = Insertion.Moving b₀ F₀ vertex-L vertex-R edge using (module At)
  raw : typ (Join.join∙ F G) → typ Z
  raw z = rebase b₀ (J.join-to-rebased-fiber .fst z)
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
  base-raw = PO.inl (pt (X ⋀∙ J.B∙)) , sym (axis b₀)
  constant-raw : (b : B) → to-base b (J.left-point a₀ b F₀) ≡ base-raw
  constant-raw b = ΣPathP (refl , sym (lUnit (axis b ∙ sym (axis b₀))))
    ∙ (λ i → PO.inl (PO.push (PO.inr b) (~ i)) ,
      compPath-filler' (axis b) (sym (axis b₀)) (~ i))
  constant-base : (b : B) → vertex-L b F₀ ≡ J.Rebase.on-fiber .fst base-raw
  constant-base b = cong (J.Rebase.on-fiber .fst) (constant-raw b)

  axis-at-base : (x : typ F) → vertex-L b₀ x ≡ pt Z
  axis-at-base x = edge b₀ refl x ∙ sym (edge b₀ refl F₀) ∙ c
  other-axis : (b : B) → vertex-L b F₀ ≡ pt Z
  other-axis b = (constant-base b ∙ sym (constant-base b₀)) ∙ axis-at-base F₀
  null-agreement : other-axis b₀ ≡ axis-at-base F₀
  null-agreement = cong (_∙ axis-at-base F₀) (rCancel (constant-base b₀))
    ∙ sym (lUnit (axis-at-base F₀))

  curried : J.B∙ →∙ (F →∙ Z ∙)
  curried .fst b = vertex-L b , other-axis b
  curried .snd i .fst x = axis-at-base x i
  curried .snd i .snd = subst (λ p → PathP (λ i → axis-at-base F₀ i ≡ pt Z) p refl)
    (sym null-agreement) (λ i j → axis-at-base F₀ (i ∨ j)) i
  reversed-mixed : J.B∙ ⋀∙ F →∙ Z
  reversed-mixed = Smash.uncurry curried
  switch : {D E : Pointed ℓ} → D ⋀∙ E →∙ E ⋀∙ D
  switch {D} {E} = ⋀comm→ {A = D} {B = E} , refl
  mixed : F ⋀∙ J.B∙ →∙ Z
  mixed = reversed-mixed ∘∙ switch
  inverse-second-loop : F ⋀∙ Ω J.B∙ →∙ Ω Z
  inverse-second-loop = Loop.loop-first reversed-mixed ∘∙ ((inverse-loop J.B∙ ⋀→∙ idfun∙ F) ∘∙ switch)

  module On (x : typ F) (q : b₀ ≡ b₀) where
    y : typ G
    y = pt Y , q
    input : F ⋀ G
    input = PO.inr (x , y)
    four : adjoint .fst input
      ≡ W.word c (edge b₀ refl F₀) (edge b₀ refl x) (edge b₀ q x) (edge b₀ q F₀)
    four = cong (λ t → sym (susp .snd) ∙∙ t ∙∙ susp .snd)
      (cong-∙ (susp .fst) (merid input) (sym (merid (pt (F ⋀∙ G))))
        ∙ cong (_∙ edge b₀ refl F₀)
          (cong-∙∙ raw (sym (Join.push x G₀)) (Join.push x y) (sym (Join.push F₀ y))))
    monodromy : adjoint .fst input ≡ sym (axis-at-base x)
      ∙∙ sym (cong (λ b → vertex-L b x) q) ∙∙ axis-at-base x
    monodromy = four ∙ I.At.formula c q x (null-family-loop (λ b → vertex-L b F₀) constant-base q)
    loop-compute : inverse-second-loop .fst (PO.inr (x , q))
      ≡ sym (axis-at-base x) ∙∙ sym (cong (λ b → vertex-L b x) q) ∙∙ axis-at-base x
    loop-compute = cong (λ h → Loop.loop-curried h .fst (sym q) .fst x)
        (Iso.ret (Smash.adjunctionIso J.B∙ F Z) curried)
      ∙ cong-∙∙ (λ h → h .fst x) (sym (curried .snd)) (cong (curried .fst) (sym q)) (curried .snd)
    actual-compute : fromSusp→toΩ J.suspension-smash-to-relative .fst
        (PO.inr (x , Fiber.boundary J.g∙ .fst q))
      ≡ inverse-second-loop .fst (PO.inr (x , q))
    actual-compute = sym (cong (λ h → h .fst (PO.inr (x , Fiber.boundary J.g∙ .fst q))) adjoint-correct)
      ∙ cong (λ p → adjoint .fst (PO.inr (x , (pt Y , p)))) (sym (lUnit q))
      ∙ monodromy ∙ sym loop-compute

  abstract
    second-boundary : fromSusp→toΩ J.suspension-smash-to-relative
        ∘∙ (idfun∙ F ⋀→∙ Fiber.boundary J.g∙) ≡ inverse-second-loop
    second-boundary = ⋀→∙Homogeneous≡ (isHomogeneousPath (typ Z) refl) On.actual-compute
