{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenEtaLift where

-- An arbitrary defining system for ⟨w,a,η₁₄⟩ desuspends a right
-- η-product on S⁵. No choice of a second James map is required.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed; north; south; merid)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; bot□; botᵣIso)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import SevenFibreHopf using (module Adj)
open import LowProducts using (η)
open import MuProduct using (module Right)
open import EleventhDescent using (A)
open import TwelfthFourthTest using (E)
import TwelfthLower
import StemSeven.EtaPre as P
import TodaIndeterminacy
import NineSpectrumShuffle
open IsGroupHom

abstract
  natural : {m n : ℕ} (X : Pointed₀) (g : S₊∙ (suc m) →∙ S₊∙ (suc n))
    (x : π' (suc n) (Ω (Cubical.HITs.Susp.Susp∙ (typ X)))) →
    ST.map (_∘∙ suspMap m g) (fst (Adj.up X n) x) ≡ fst (Adj.up X m) (ST.map (_∘∙ g) x)
  natural {m} {n} X g = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂
    (cong (Iso.fun (botᵣIso {A = X} (suc n)) u ∘∙_) (sym (P.With.to-normal g))
      ∙ ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , sym (rUnit refl)))

module At (w : S₊∙ 7 →∙ S₊∙ 4) (a : S₊∙ 14 →∙ S₊∙ 7) where
  private
    X = S₊∙ 4
    σ = toSuspPointed X
    module J = NineSpectrumShuffle.At σ w a (η 11)
    module V = GroupStr (snd A)
    module Y = GroupStr (snd TwelfthLower.AtSix.A)
    module U = Adj X 15
    module L = Adj X 14
    R = Right.by-η (S₊∙ 5) 13
    module I = TodaIndeterminacy.Spheres w a (η 11)

    abstract
      first : isInKer (suspMapπ'Hom {A = X} 6) ∣ w ∣₂ → T.∥ J.L.Left ∥₁
      first p = Iso.fun ST.PathIdTrunc₀Iso (sym (Iso.ret (fst (Adj.adj X 6)) ∣ σ ∘∙ w ∣₂)
        ∙ cong (fst (Adj.down X 6)) (cong ∣_∣₂ (sym (bot□ 6 w)) ∙ p)
        ∙ pres1 (snd (Adj.down X 6)))

      shuffle : (p : J.L.Left) (q : J.R.Left) (r : J.R.Right) →
        fst R (V.inv (fst L.up (J.L.value p q))) ≡ fst E (J.R.value q r)
      shuffle p q r = presinv (snd R) (fst L.up (J.L.value p q)) ∙ cong Y.inv
        (natural X (η 12) (J.L.value p q)
          ∙ cong (fst U.up) (J.With.shuffle p q r
            (isConnectedPath 3 (isConnectedSubtr 4 2 (sphereConnected 5)) _ _))
          ∙ presinv (snd U.up) (ST.map (σ ∘∙_) (J.R.value q r)))
        ∙ GroupTheory.invInv TwelfthLower.AtSix.A (fst U.up (ST.map (σ ∘∙_) (J.R.value q r)))
        ∙ unit (J.R.value q r)
        where
        unit : (y : π' 16 X) → fst U.up (ST.map (σ ∘∙_) y) ≡ fst E y
        unit = ST.elim (λ _ → ST.isSetPathImplicit) λ v → cong ∣_∣₂ (sym (bot□ 15 v))

  abstract
    lift-product : isInKer (suspMapπ'Hom {A = X} 6) ∣ w ∣₂ →
      (y : π' 16 X) → I.K.Member y → T.∥ Σ[ x ∈ fst A ] fst R x ≡ fst E y ∥₁
    lift-product p y m = T.map2 (λ { l (q , r , t) →
      V.inv (fst L.up (J.L.value l q)) , shuffle l q r ∙ cong (fst E) t })
      (first p) (transport (sym (I.agree y)) m)
