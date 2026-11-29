{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.EMRecognition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (hasType)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.Functions.Embedding using (isEmbedding; isEmbedding→hasPropFibers)
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group; makeAbGroup)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; EH)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; EM-raw; EM-raw→EM; ptEM-raw; 0ₖ)
import Cubical.Homotopy.EilenbergMacLane.Base as EMBase
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (isConnectedEM; isConnectedEM₁; ΩEM₁Iso; EM≃ΩEM+1; EM→ΩEM+1)
import Cubical.HITs.EilenbergMacLane1 as E₁
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Susp as S

private
  variable
    ℓ ℓ' : Level

-- A map between connected types is an equivalence when its actual
-- map on loops is an equivalence. No truncation of the loop data is used.
connected-loop-detection : {A : Type ℓ} {B : Type ℓ'}
  (a₀ : A) (f : A → B) → isConnected 2 A → isConnected 2 B
  → isEquiv (cong f :> ((a₀ ≡ a₀) → f a₀ ≡ f a₀)) → isEquiv f
connected-loop-detection {A = A} {B = B} a₀ f conA conB loop-eq .equiv-proof b =
  center , (λ z → fiber-prop center z)
  where
  embed : isEmbedding f
  embed a a' = Tr.rec (isPropIsEquiv (cong f))
    (λ p → Tr.rec (isPropIsEquiv (cong f))
      (λ q → subst (λ z → isEquiv (cong f :> ((z ≡ a') → f z ≡ f a'))) p
        (subst (λ z → isEquiv (cong f :> ((a₀ ≡ z) → f a₀ ≡ f z))) q loop-eq))
      (isConnectedPath 1 conA a₀ a' .fst))
    (isConnectedPath 1 conA a₀ a .fst)
  fiber-prop : isProp (fiber f b)
  fiber-prop = isEmbedding→hasPropFibers embed b
  center : fiber f b
  center = Tr.rec fiber-prop (λ p → a₀ , p) (isConnectedPath 1 conB (f a₀) b .fst)

-- Recognition in degree one retains the literal group homomorphism
-- into the loops of the supplied connected groupoid.
module GroupoidModel (G : Group ℓ) (Y : Pointed ℓ')
  (conY : isConnected 2 (typ Y)) (hY : isGroupoid (typ Y))
  (loop : fst G ≃ (pt Y ≡ pt Y))
  (multiply : (g h : fst G)
    → fst loop (GroupStr._·_ (snd G) g h) ≡ fst loop g ∙ fst loop h) where

  classify : E₁.EM₁ G → typ Y
  classify = E₁.rec' G hY (pt Y) (fst loop) multiply

  loop-naturality : (p : Path (E₁.EM₁ G) E₁.embase E₁.embase)
    → cong classify p ≡ fst loop (Iso.fun (ΩEM₁Iso G) p)
  loop-naturality p = sym (cong (cong classify) (Iso.ret (ΩEM₁Iso G) p))

  loops-equivalence : isEquiv (cong classify :> ((E₁.embase ≡ E₁.embase) → pt Y ≡ pt Y))
  loops-equivalence = subst isEquiv (sym (funExt loop-naturality))
    (snd (compEquiv (isoToEquiv (ΩEM₁Iso G)) loop))

  equivalence : (E₁.EM₁ G , E₁.embase) ≃∙ Y
  equivalence = (classify , connected-loop-detection E₁.embase classify
    (isConnectedEM₁ G) conY loops-equivalence) , refl

raw-point : (n : ℕ) (G : AbGroup ℓ)
  → EM-raw→EM G (suc n) (ptEM-raw {n = suc n} {G = G}) ≡ 0ₖ (suc n)
raw-point zero G = refl
raw-point (suc n) G = refl

module SuspensionReader (n : ℕ) (G : AbGroup ℓ) (Y : Pointed ℓ')
  (hY : isOfHLevel (4 + n) (typ Y))
  (f : EM G (suc n) → pt Y ≡ pt Y) (f₀ : f (0ₖ (suc n)) ≡ refl) where

  raw : EM-raw G (2 + n) → typ Y
  raw S.north = pt Y
  raw S.south = pt Y
  raw (S.merid a i) = f (EM-raw→EM G (suc n) a) i

  classify : EM G (2 + n) → typ Y
  classify = Tr.rec hY raw

  raw-loop-naturality : (a : EM-raw G (suc n))
    → cong raw (S.merid a ∙ sym (S.merid (ptEM-raw {n = suc n} {G = G})))
      ≡ f (EM-raw→EM G (suc n) a)
  raw-loop-naturality a =
    cong-∙ raw (S.merid a) (sym (S.merid (ptEM-raw {n = suc n} {G = G})))
    ∙ cong (f (EM-raw→EM G (suc n) a) ∙_)
        (cong sym (cong f (raw-point n G) ∙ f₀))
    ∙ sym (rUnit _)

suspension-loop-naturality : (n : ℕ) (G : AbGroup ℓ) (Y : Pointed ℓ')
  (hY : isOfHLevel (4 + n) (typ Y))
  (f : EM G (suc n) → pt Y ≡ pt Y) (f₀ : f (0ₖ (suc n)) ≡ refl)
  (a : EM G (suc n))
  → cong (SuspensionReader.classify n G Y hY f f₀) (EM→ΩEM+1 (suc n) a) ≡ f a
suspension-loop-naturality zero G Y hY f f₀ =
  SuspensionReader.raw-loop-naturality zero G Y hY f f₀
suspension-loop-naturality (suc n) G Y hY f f₀ = Tr.elim
  (λ _ → isOfHLevelSuc (3 + n) (isOfHLevelPath' (3 + n)
    (isOfHLevelPath' (4 + n) hY _ _) _ _))
  (SuspensionReader.raw-loop-naturality (suc n) G Y hY f f₀)

module Deloop (n : ℕ) (G : AbGroup ℓ) (Y : Pointed ℓ')
  (conY : isConnected 2 (typ Y)) (hY : isOfHLevel (4 + n) (typ Y))
  (model : EM∙ G (suc n) ≃∙ Ω Y) where

  module Reader = SuspensionReader n G Y hY (fst (fst model)) (snd model)
  open Reader public using (classify)

  loop-naturality : (a : EM G (suc n))
    → cong classify (EM→ΩEM+1 (suc n) a) ≡ fst (fst model) a
  loop-naturality = suspension-loop-naturality n G Y hY (fst (fst model)) (snd model)

  loop-map : (pt (EM∙ G (2 + n)) ≡ pt (EM∙ G (2 + n))) → pt Y ≡ pt Y
  loop-map = cong classify

  loop-equivalence : isEquiv loop-map
  loop-equivalence = subst isEquiv (sym (funExt agree))
    (snd (compEquiv (invEquiv (EM≃ΩEM+1 (suc n))) (fst model)))
    where
    agree : (p : pt (EM∙ G (2 + n)) ≡ pt (EM∙ G (2 + n)))
      → loop-map p ≡ fst (fst model) (invEq (EM≃ΩEM+1 (suc n)) p)
    agree p = sym (cong loop-map (secEq (EM≃ΩEM+1 (suc n)) p))
      ∙ loop-naturality (invEq (EM≃ΩEM+1 (suc n)) p)

  equivalence : EM∙ G (2 + n) ≃∙ Y
  equivalence = (classify , connected-loop-detection (0ₖ (2 + n)) classify
    (isConnectedSubtr' (suc n) 2 (isConnectedEM (2 + n))) conY loop-equivalence) , refl

-- The coefficient group for a simply connected 2-type is its actual
-- double loop space. Set-truncation is unnecessary because the supplied
-- h-level bound already makes those loops a set.
module DoubleLoops (Y : Pointed ℓ) (hY : isOfHLevel 4 (typ Y)) where
  coefficient : AbGroup ℓ
  coefficient = makeAbGroup {G = typ (Ω (Ω Y))} refl _∙_ sym
    (hY (pt Y) (pt Y) refl refl) assoc
    (λ p → sym (rUnit p)) rCancel (EH {A = Y} 0)

  loop-model : isConnected 3 (typ Y) → EM∙ coefficient 1 ≃∙ Ω Y
  loop-model conY = GroupoidModel.equivalence (AbGroup→Group coefficient) (Ω Y)
    (isConnectedPath 2 conY (pt Y) (pt Y)) (hY (pt Y) (pt Y))
    (idEquiv _) (λ p q → refl)

-- Every pointed (n+1)-connected (n+2)-type has a same-universe
-- Eilenberg--Mac Lane model. The proof builds the coefficients and the
-- pointed equivalence; neither is an input to this theorem.
connected-truncated-model : (n : ℕ) (Y : Pointed ℓ)
  → isConnected (3 + n) (typ Y) → isOfHLevel (4 + n) (typ Y)
  → Σ[ G ∈ AbGroup ℓ ] (EM∙ G (2 + n) ≃∙ Y)
connected-truncated-model zero Y conY hY =
  DoubleLoops.coefficient Y hY ,
  Deloop.equivalence 0 (DoubleLoops.coefficient Y hY) Y
    (isConnectedSubtr 2 1 conY) hY (DoubleLoops.loop-model Y hY conY)
connected-truncated-model (suc n) Y conY hY =
  fst loop-stage , Deloop.equivalence (suc n) (fst loop-stage) Y
    (isConnectedSubtr' (2 + n) 2 conY) hY (snd loop-stage)
  where
  loop-stage : Σ[ G ∈ AbGroup _ ] (EM∙ G (2 + n) ≃∙ Ω Y)
  loop-stage = connected-truncated-model n (Ω Y)
    (isConnectedPath (3 + n) conY (pt Y) (pt Y)) (hY (pt Y) (pt Y))
