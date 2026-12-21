{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuConeExact where

-- For any attaching map S¹⁸ → S¹⁵, every ninth-stem class lifts
-- across the collapse. Desuspend once and use the vanishing twelfth
-- stem to form a coextension. No nullhomotopy must be chosen globally.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm; isSurjective)
open import StableStems.Range using (module Stem)
open import LowProducts using (ν)
open import Cubical.HITs.Sn using (sphereConnected)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.HITs.Susp using (merid)
open import SuspendedClasses using (pointed)
import ThirteenCells as Cells
import TwelfthStable
import Toda
open ST using (∣_∣₂)

Nine = Stem.G 9 8
E = fst (Stem.step 9 7)

module At (f : S₊∙ 18 →∙ S₊∙ 15) where
  open Cells.At f public using (Cν; inc; q; top; bottom)
  module C = Cells.At f
  Cone = π'Gr 27 Cν
  after = π'∘∙Hom 27 (suspMap 17 f)
  module Raise (g : S₊∙ 27 →∙ S₊∙ 18) where
    module L = Toda.Triple (idfun∙ (S₊∙ 15)) f g
    opaque
      exists : T.∥ L.Right ∥₁
      exists = Iso.fun (ST.PathIdTrunc₀Iso {a = f ∘∙ g} {b = const∙ _ _})
        (isContr→isProp (TwelfthStable.stable 1) ∣ f ∘∙ g ∣₂ (1π' 27))

      projects : (h : L.Right) → fst top ∣ L.coextension h ∣₂ ≡ fst E ∣ g ∣₂
      projects h = cong ∣_∣₂ (L.lift h)

  opaque
    preimage : (x : fst (Stem.G 9 7)) → isInIm top (fst E x)
    preimage = ST.elim (λ _ → isProp→isSet T.squash₁) λ g →
      T.map (λ h → ∣ Raise.L.coextension g h ∣₂ , Raise.projects g h) (Raise.exists g)

    onto : isSurjective top
    onto y = subst (isInIm top) (secEq E y) (preimage (invEq E y))

    onward : (x : fst (Stem.G 13 0)) → isInKer top (fst bottom x)
    onward = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      pointed (isConnectedSubtr 3 17 (sphereConnected 19)) _ _ (funExt λ _ → sym (merid (pt (S₊∙ 18))))

    kernel : (x : fst Cone) → isInKer top x ≡ isInIm bottom x
    kernel x = hPropExt (GroupStr.is-set (snd Nine) _ _) T.squash₁ (C.top-kernel x)
      (T.rec (GroupStr.is-set (snd Nine) _ _) λ { (u , t) → cong (fst top) (sym t) ∙ onward u })

    zero : (y : fst Nine) → isInKer after y
    zero y = isContr→isProp (TwelfthStable.stable 2) (fst after y) (1π' 28)

    exact : (y : fst Nine) → isInIm top y ≡ isInKer after y
    exact y = hPropExt T.squash₁ (ST.squash₂ _ _) (λ _ → zero y) (λ _ → onto y)

open At (ν 10) public
