{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthBinaryInjection where

-- The ninth-stem attaching image is zero. Only the Moore group of
-- the exceptional James fibre can contribute to the kernel of E₆.
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
import JamesInvariant
import SixthMooreInclusion
import SixthMooreTwenty as M
import WhiteheadPostNine as Whitehead
open import SixthSuspensionKernel using (module W)
open import ThreeByThree using (send; Period)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import FourteenthSixDescent using (A₆; E₆)
open import AdditiveAdjunction using (module On)
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (bot□)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import HopfStable.Connectivity using (connected-pi'-contractible)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import SevenFibreHopf using (module Source)
open import SevenRestriction using (encode; u; letter; one)

import JamesCupLift
import SixthFibre
import Cubical.HITs.SetTruncation as ST
open S using (∣_∣₂)
open IsGroupHom
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import StablePrecomposition using (module StableRight)
private
  module Cup = JamesCupLift.At 4
  bottom : S₊∙ 11 →∙ Ω (Ω (S₊∙ 13))
  bottom = Ω→ (toSuspPointed (S₊∙ 12)) ∘∙ toSuspPointed (S₊∙ 11)
  abstract
    connected-bottom : isConnectedFun 21 (fst bottom)
    connected-bottom = isConnectedComp _ _ 21
      (isConnectedΩ→ 21 (toSuspPointed (S₊∙ 12))
        (isConnectedFunSubtr 22 2 _ (isConnectedσ 11 {A = S₊∙ 12} (sphereConnected 12))))
      (isConnectedFunSubtr 21 1 _ (isConnectedσ 10 {A = S₊∙ 11} (sphereConnected 11)))

  module At (h : Cup.James) (p : Cup.Agreement encode u h) where
    open SixthFibre.On h p using (module D; module G; module F; connected)
    module L = JamesInvariant.Loop.On h
    δ = boundary h
    k = δ ∘∙ bottom
    K = π'Gr 19 G.fib
    out = G.fib→A 19
    module R = SixthMooreInclusion.At h p
    include = G.A→B 19
    adj = fst (Source.adj 19)

    abstract
      three : (x : fst K) → Period 3 K x
      three x = T.rec (ST.squash₂ _ _) (λ { (v , t) →
        T.rec (ST.squash₂ _ _) (λ { (a , s) → cong (pos 3 ℤ[ K ]·_) (sym s)
          ∙ send {n = 3} (π'∘∙Hom 19 v) a (M.period a) }) (post-surjective 19 v t x) }) R.comparison

      square : (x : fst A₆) → fst E₆ x ≡ fst (Source.up 19) (fst (F.fib→A 19) (fst include x))
      square = S.elim (λ _ → S.isSetPathImplicit) λ f →
        cong ∣_∣₂ (bot□ {A = S₊∙ 6} 19 f)
        ∙ cong (fst (Source.up 19)) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      choose : T.∥ Σ[ w ∈ (S₊∙ 11 →∙ S₊∙ 6) ] ∣ D.j ∘∙ w ∣₂ ≡ ∣ k ∣₂ ∥₁
      choose = T.rec T.squash₁ (λ { (v , t) → represent v t })
        (G.Ker-B→fib⊂Im-A→B 9 ∣ k ∣₂ (isContr→isProp
          (connected-pi'-contractible {A = G.fib} 9 (isConnectedSubtr 12 5 connected)) _ _))
        where
        represent : (v : π' 11 (S₊∙ 6)) → fst (G.A→B 10) v ≡ ∣ k ∣₂ →
          T.∥ Σ[ w ∈ (S₊∙ 11 →∙ S₊∙ 6) ] ∣ D.j ∘∙ w ∣₂ ≡ ∣ k ∣₂ ∥₁
        represent = S.elim (λ _ → isProp→isSet λ _ _ → funExt (λ _ → T.squash₁ _ _))
          λ w t → T.∣ w , t ∣₁

      compare : (w : S₊∙ 11 →∙ S₊∙ 6) → ∣ D.j ∘∙ w ∣₂ ≡ ∣ k ∣₂ →
        (z : π' 20 (S₊∙ 11)) → fst include (fst (π'∘∙Hom 19 w) z) ≡
          fst (π'∘∙Hom 19 δ) (fst (π'∘∙Hom 19 bottom) z)
      compare w t = S.elim (λ _ → S.isSetPathImplicit) λ z →
        cong ∣_∣₂ (sym (∘∙-assoc D.j w z)) ∙ cong (S.map (_∘∙ z)) t
          ∙ cong ∣_∣₂ (∘∙-assoc δ bottom z)

      death : (w : S₊∙ 11 →∙ S₊∙ 6) → ∣ D.j ∘∙ w ∣₂ ≡ ∣ k ∣₂ → isInKer W.E ∣ w ∣₂
      death w t = cong ∣_∣₂ (bot□ {A = S₊∙ 6} 10 w)
        ∙ cong (fst (Source.up 10)) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl)
          ∙ cong (fst (F.fib→A 10)) t ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))
        ∙ pres1 (snd (Source.up 10))

      reduce : (w : S₊∙ 11 →∙ S₊∙ 6) → isInKer W.E ∣ w ∣₂ →
        (z : π' 20 (S₊∙ 11)) → fst (π'∘∙Hom 19 w) z ≡ 1π' 20
      reduce w e = S.elim (λ _ → S.isSetPathImplicit) λ z →
        let f = StableRight.precompose 9 0 z (S₊∙ 6) in
        T.rec (S.squash₂ _ _) (λ { (n , q) → sym (cong (fst f) q)
          ∙ homPresℤ· f W.square n ∙ cong (n ℤ[ A₆ ]·_) (Whitehead.vanishes ∣ z ∣₂)
          ∙ rUnitℤ· A₆ n }) (W.kernel→multiple ∣ w ∣₂ e)

      trace : (x : fst A₆) → isInKer E₆ x → isInKer include x
      trace x e = T.rec2 (S.squash₂ _ _) (λ { (w , t) (v , r) → T.rec (S.squash₂ _ _)
        (λ { (z , s) → sym (compare w t z ∙ cong (fst (π'∘∙Hom 19 δ)) s ∙ r)
          ∙ cong (fst include) (reduce w (death w t) z) ∙ pres1 (snd include) })
        (post-surjective 19 bottom connected-bottom (ST.map (On.At.down (Ω (S₊∙ 13)) 19) v)) }) choose
        (L.At.exact-next 19 (fst include x)
          (sym (Iso.ret adj _) ∙ cong (Iso.inv adj) (sym (square x) ∙ e) ∙ pres1 (snd (Source.down 19))))

      kernel : (x : fst A₆) → isInKer E₆ x → Period 3 A₆ x
      kernel x r = T.rec (S.squash₂ _ _) (λ { (a , t) →
        cong (pos 3 ℤ[ A₆ ]·_) (sym t) ∙ send {n = 3} out a (three a) })
        (G.Ker-A→B⊂Im-fib→A 19 x (trace x r))

abstract
  kernel : (x : fst A₆) → isInKer E₆ x → Period 3 A₆ x
  kernel x e = T.rec (S.squash₂ _ _) (λ { (h , p) → At.kernel h p x e }) (Cup.extension encode one u letter)
