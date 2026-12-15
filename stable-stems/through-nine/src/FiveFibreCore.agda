{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveFibreCore where

-- The fibre argument only requires a lift of the suspension unit.
-- In particular, it is independent of the chosen nullhomotopy of
-- the bottom letter and the normalization of the James map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoFunInjective)
open import Cubical.Functions.Embedding using (isEmbedding; isEquiv→isEmbedding)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (fiberProjIso)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□; botᵣIso)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; isSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import LoopDetection using (Mod; Killed)
open import FibreCohomology using (fibre)
import NineJamesDetection as Detection
import FiveRestriction as R

James = Ω (S₊∙ 5) →∙ Ω (S₊∙ 9)
Comparison : James → Type₁
Comparison h = (A : AbGroup ℓ-zero) → Killed 2 (AbGroup→Group A) →
  isEmbedding (R.Extend.compare A 15 (fst h))

private
  X = S₊∙ 4
  A₄ = π'Gr 12 X
  E = suspMapπ'Hom {A = X} 12
  σ = toSuspPointed X
  open IsGroupHom

module Outer (h : James) where
  module F = π'LES h
  project = F.fib→A 12

  abstract
    connected-projection : isConnectedFun 8 (λ (a : typ F.fib) → fst a)
    connected-projection x = isConnectedRetractFromIso 8
      (invIso (fiberProjIso _ (λ x → fst h x ≡ refl) x))
      (isConnectedPath 8 (isConnectedPath 9 (sphereConnected 9) _ _) _ _)

    connected : isConnected 5 (typ F.fib)
    connected = connectedFunPresConnected 5 {f = fst}
      (isConnectedPath 5 (sphereConnected 5) _ _) (isConnectedFunSubtr 5 3 _ connected-projection)

    faithful : isSurjective (π'∘∙Hom 13 h) → isInjective project
    faithful onto x r = T.rec (S.squash₂ _ _) (λ { (y , e) → sym e
      ∙ F.Im-A→B⊂Ker-B→fib 12 y (onto y) }) (F.Ker-fib→A⊂Im-B→fib 12 x r)

module Lifted (h : James) (j : S₊∙ 4 →∙ π'LES.fib h)
  (triangle : (x : S₊ 4) → fst (fst j x) ≡ fst σ x) where
  module L = Outer h
  module G = π'LES j
  V = π'Gr 12 G.fib
  include = G.A→B 12

  abstract
    connected : isConnected 7 (typ G.fib)
    connected = isConnectedFunCancel' (fst j) fst 7 L.connected-projection
      (subst (isConnectedFun 7) (sym (funExt triangle))
        (isConnectedFunSubtr 7 1 _ (isConnectedσ 3 {A = X} (sphereConnected 4)))) (pt L.F.fib)

    acyclic : Comparison h → Mod 2 G.fib 13
    acyclic comparison A two = fibre (fst j) (isConnectedSubtr 3 2 L.connected) A 13
      (isEquiv→isEmbedding (R.restriction (fst h) refl (fst j) triangle A 14 (comparison A two)))
      (pt L.F.fib)

    halves : Comparison h → (x : fst V) → T.∥ Σ[ v ∈ fst V ] pos 2 ℤ[ V ]· v ≡ x ∥₁
    halves comparison = Detection.For.halves G.fib (isConnectedSubtr 4 3 connected) 10
      (acyclic comparison)

    bottom-injective : Killed 2 A₄ → Comparison h → isInjective include
    bottom-injective two comparison x e = T.rec (S.squash₂ _ _) (λ { (y , r) →
      T.rec (S.squash₂ _ _) (λ { (z , s) → sym r
        ∙ cong (fst (G.fib→A 12)) (sym s) ∙ homPresℤ· (G.fib→A 12) z (pos 2)
        ∙ two _ }) (halves comparison y) }) (G.Ker-A→B⊂Im-fib→A 12 x e)

  private
    adj = S.setTruncIso (botᵣIso {A = X} 13)
    abstract
      square : (x : fst A₄) → fst E x ≡ Iso.fun adj (fst L.project (fst include x))
      square = S.elim (λ _ → S.isSetPathImplicit) λ u →
        cong S.∣_∣₂ (bot□ {A = X} 12 u)
        ∙ cong (Iso.fun adj) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
          (funExt (λ a → sym (triangle (fst u a))))))

  abstract
    injective : Killed 2 A₄ → Comparison h → isSurjective (π'∘∙Hom 13 h) → isInjective E
    injective two comparison onto x e = bottom-injective two comparison x
      (L.faithful onto (fst include x) (isoFunInjective adj _ _
        (sym (square x) ∙ e ∙ sym (pres1 (snd E)) ∙ square _)
        ∙ cong (fst L.project) (pres1 (snd include)) ∙ pres1 (snd L.project)))
