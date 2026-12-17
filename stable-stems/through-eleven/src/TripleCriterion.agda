{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TripleCriterion where

-- Vanishing of the first possible homotopy group raises connectivity.
-- Conversely a comparison connected through the critical degree must
-- be injective on the corresponding James column.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Functions.Embedding
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (πGr; GrIso-πΩ-π; π'Gr≅πGr; π')
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; hLevelEM)
open import Cubical.HITs.Susp using (Susp∙; toSusp)
open import FibreCohomology using (pull)
open import TorsionSections using (Loops)
import TorsionRestriction
import SuspensionRestriction as R

private
  raise : (X : Pointed₀) (n : ℕ) → isConnected 2 (typ X) → isConnected (suc n) (typ (Ω X))
    → isConnected (suc (suc n)) (typ X)
  raise X n c d = T.∣ pt X ∣ₕ , T.elim (λ _ → isOfHLevelPath _ (T.isOfHLevelTrunc _) _ _)
    (λ y → Iso.inv (T.PathIdTruncIso (suc n)) (fst (T.rec isPropIsContr
      (λ p → subst (λ z → isConnected (suc n) (pt X ≡ z)) p d)
      (fst (isConnectedPath 1 c (pt X) y)))))

  promote : (X : Pointed₀) (n : ℕ) → isConnected (suc (suc n)) (typ X)
    → isContr (fst (πGr n X)) → isConnected (suc (suc (suc n))) (typ X)
  promote X zero c d = raise X 1 c (isOfHLevelRetractFromIso 0 (invIso T.setTruncTrunc2Iso) d)
  promote X (suc n) c d = raise X (suc (suc n)) (isConnectedSubtr' (suc n) 2 c)
    (promote (Ω X) n (isConnectedPath _ c _ _) (isOfHLevelRetractFromIso 0
      (fst (GrIso-πΩ-π {A = X} n)) d))

abstract
  higher : (X : Pointed₀) (n : ℕ) → isConnected (suc (suc n)) (typ X)
    → isContr (π' (suc n) X) → isConnected (suc (suc (suc n))) (typ X)
  higher X n c d = promote X n c
    (isOfHLevelRetractFromIso 0 (invIso (fst (π'Gr≅πGr n X))) d)

private
  retract-lift : {X Y : Type₀} (j : X → Y) (r : Y → X) →
    Loops r → ((x : X) → r (j x) ≡ x) → isEmbedding j
  equiv-proof (retract-lift j r e law x y) p = equiv-proof (lCancelIsEquiv (cong r) (cong j)
    (isEquiv→isEmbedding (subst isEquiv (sym (funExt law)) (snd (idEquiv _))) x y)
    (subst (λ z → isEquiv (cong {x = j x} {y = z} r)) p (e _))) p
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)

module On (X : Pointed₀) (V : Type₀) (c : isConnected 3 V)
  (h : typ (Ω (Susp∙ (typ X))) → V) (v : V)
  (j : typ X → fiber h v) (a : (x : typ X) → fst (j x) ≡ toSusp X x)
  (b : isConnected 3 (fiber h v)) (A : AbGroup ℓ-zero) (n : ℕ) where
  open R.On X V c using (module Extend)
  private
    Y = EM A n
    Z = EM A (suc n)
    module E = Extend A (suc n)
    f : (u : V) → (typ X → Z) → fiber h u → Z
    f u t z = E.extend t (fst z)

    test : isConnected (suc n) (fiber j (j (pt X))) → isEquiv (pull j Y)
    test e = isEmbedding×isSurjection→isEquiv (emb , onto)
      where
      connected : isConnectedFun (suc n) j
      connected z = T.rec isPropIsContr (λ p → subst (λ u → isConnected (suc n) (fiber j u)) p e)
        (fst (isConnectedPath 1 (isConnectedSubtr 2 1 b) (j (pt X)) z))
      emb : isEmbedding (pull j Y)
      emb l r = isoToIsEquiv (compIso start (compIso middle end))
        where
        start : Iso (l ≡ r) ((u : fiber h v) → l u ≡ r u)
        start = iso funExt⁻ funExt (λ _ → refl) (λ _ → refl)
        middle = elim.isIsoPrecompose j (suc n)
          (λ u → (l u ≡ r u) , isOfHLevelPath' (suc n) (hLevelEM A n) _ _) connected
        end : Iso ((x : typ X) → l (j x) ≡ r (j x)) (pull j Y l ≡ pull j Y r)
        end = iso funExt funExt⁻ (λ _ → refl) (λ _ → refl)
      onto : (u : typ X → Y) → PT.∥ fiber (pull j Y) u ∥₁
      onto u = PT.∣ (λ z → Extend.extend A n u (fst z)) ,
        funExt (λ x → cong (Extend.extend A n u) (a x) ∙ Extend.letter A n u x) ∣₁

    emb : isConnected (suc n) (fiber j (j (pt X))) → (u : V) → isEmbedding (f u)
    emb e u = T.rec isPropIsEmbedding (λ p → subst (λ z → isEmbedding (f z)) p base)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 1 c) v u))
      where
      base : isEmbedding (f v)
      base = retract-lift (f v) (pull j Z) (TorsionRestriction.On.At.loops A n j (test e))
        (λ t → funExt (λ x → cong (E.extend t) (a x) ∙ E.letter t x))

  abstract
    reflect : isConnected (suc n) (fiber j (j (pt X))) →
      (s t : V → typ X → Z) → E.compare h s ≡ E.compare h t → s ≡ t
    reflect e s t p = funExt λ u → invEq (cong (f u) , emb e u _ _) (funExt λ { (w , q) →
      sym (cong (λ z → E.extend (s z) w) q) ∙ funExt⁻ p w ∙ cong (λ z → E.extend (t z) w) q })
