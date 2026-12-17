{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaDegreeShuffle where

-- With a common period b for the outer maps and enough suspensions,
-- postcomposition by f evaluates the entire companion bracket
-- ⟨g,h,b⟩ at one value. It is the negative of b times any value
-- in ⟨f,g,h⟩. The two defining systems need not be compatible.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import HigherStems.SuspendedDegree using (suspended-source-degree)
import NineSpectrumShuffle
import TodaCoset
import TodaTorsion

module For {m n d : ℕ} {D : Pointed₀}
  (f : S₊∙ (suc (suc d)) →∙ D)
  (g : S₊∙ (suc n) →∙ S₊∙ (suc (suc d)))
  (h : S₊∙ (suc m) →∙ S₊∙ (suc n)) (b : ℕ) where
  module K = TodaTorsion.For f g h
  module Companion = TodaCoset.For g h (degree m b)
  open Companion.B.K public using (Member; Candidate)
  private
    module J = NineSpectrumShuffle.At f g h (degree m b)
    open K.C using (G; R; post)
    module V = GroupStr (snd G)
    module L = K.C.B.K

  abstract
    exists : K.Last b → T.∥ L.Candidate ∥₁ → T.∥ Candidate ∥₁
    exists bh c = T.rec T.squash₁ (λ { (x , hx) → T.map2
      (λ { (_ , q , _) r → J.R.value q r ,
        transport (Companion.B.agree _) T.∣ q , r , refl ∣₁ })
      (transport (sym (K.C.B.agree x)) hx)
      (Iso.fun ST.PathIdTrunc₀Iso (source-degree m b h ∙ bh)) }) c

  module With (conn : isConnected 3 (typ D)) (onto : isSurjective K.suspension)
    (af : K.First b) (bh : K.Last b) where
    private module Common = K.Common onto b af bh

    abstract
      shuffle : (x : fst G) → L.Member x → (y : fst R) → Member y →
        V.inv (fst post y) ≡ pos b ℤ[ G ]· x
      shuffle x hx y hy = compute
        (transport (sym (K.C.B.agree x)) hx) (transport (sym (Companion.B.agree y)) hy)
        where
        compute : J.L.InBracket x → J.R.InBracket y → V.inv (fst post y) ≡ pos b ℤ[ G ]· x
        compute = T.rec2 (V.is-set _ _) λ { (p , _ , _) (q , r , e) →
          cong (λ z → V.inv (fst post z)) (sym e) ∙ sym (J.With.shuffle p q r conn)
          ∙ suspended-source-degree m b (J.L.extension p ∘∙ J.L.coextension q)
          ∙ sym (Common.computes T.∣ x , hx ∣₁
            (J.L.value p q , transport (K.C.B.agree _) T.∣ p , q , refl ∣₁))
          ∙ Common.computes T.∣ x , hx ∣₁ (x , hx) }
