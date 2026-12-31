{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TodaPeriodTest where

-- A multiple of a bracket lies in the image of its first letter
-- whenever the last letter has that period. It therefore suffices
-- to check the period after any map faithful on that image.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import HigherStems.SuspendedDegree using (suspended-source-degree)
import NineSpectrumShuffle
import TodaIndeterminacy
open IsGroupHom

module At {ℓ n : ℕ} {B D : Pointed₀} (f : B →∙ D) (g : S₊∙ (suc ℓ) →∙ B)
  (h : S₊∙ (suc n) →∙ S₊∙ (suc ℓ)) (m : ℕ) (conn : isConnected 3 (typ D))
  (period : pos m ℤ[ π'Gr n (S₊∙ (suc ℓ)) ]· ST.∣ h ∣₂ ≡ GroupStr.1g (snd (π'Gr n (S₊∙ (suc ℓ))))) where
  module L = TodaIndeterminacy.Spheres f g h
  G = π'Gr (suc n) D
  post = π'∘∙Hom (suc n) f
  private
    module J = NineSpectrumShuffle.At f g h (degree n m)
    module V = GroupStr (snd (π'Gr (suc n) B))
    module A = GroupStr (snd G)

  abstract
    multiple : (x : fst G) → L.K.Member x → isInIm post (pos m ℤ[ G ]· x)
    multiple x b = T.map2 (λ { (p , q , e) r → V.inv (J.R.value q r) ,
      presinv (snd post) (J.R.value q r) ∙ sym (J.With.shuffle p q r conn)
        ∙ suspended-source-degree n m (J.L.extension p ∘∙ J.L.coextension q)
        ∙ cong (pos m ℤ[ G ]·_) e })
      (transport (sym (L.agree x)) b) (Iso.fun ST.PathIdTrunc₀Iso (source-degree n m h ∙ period))

    detect : {W : Group₀} (q : GroupHom G W)
      (faithful : (t : fst (π'Gr (suc n) B)) → isInKer q (fst post t) → isInKer post t)
      (x : fst G) → L.K.Member x →
      pos m ℤ[ W ]· fst q x ≡ GroupStr.1g (snd W) → pos m ℤ[ G ]· x ≡ A.1g
    detect q faithful x b z = T.rec (A.is-set _ _) (λ { (t , p) → sym p ∙
      faithful t (cong (fst q) p ∙ homPresℤ· q x (pos m) ∙ z) }) (multiple x b)
