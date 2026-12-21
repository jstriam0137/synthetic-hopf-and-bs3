{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthTrace where

-- The fibre calculation makes the attaching homomorphism
-- surjective.  Use the geometric boundary so that its precomposition
-- with the double suspension unit is still visible.
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
import JamesInvariant
import SixthFibreGap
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
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import HopfStable.Connectivity using (connected-pi'-contractible)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import SevenFibreHopf using (module Source)
open import SevenRestriction using (encode; u; letter; one)
import TwelfthLower
open TwelfthLower.AtSix using (E₆) renaming (B to A)

import JamesCupLift
import SixthFibre
import Cubical.HITs.SetTruncation as ST
open S using (∣_∣₂)
open IsGroupHom
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import LowProducts using (module StableRight)
open import StableStems.Range using (module Stem)
import HopfKernel.Brunerie as Whitehead
module W = Whitehead.Critical 4
attaching = π'∘∙Hom 17 W.w

private
  module Cup = JamesCupLift.At 4
  bottom : S₊∙ 11 →∙ Ω (Ω (S₊∙ 13))
  bottom = Ω→ (toSuspPointed (S₊∙ 12)) ∘∙ toSuspPointed (S₊∙ 11)
  abstract
    connected-bottom : isConnectedFun 19 (fst bottom)
    connected-bottom = isConnectedComp _ _ 19
      (isConnectedΩ→ 19 (toSuspPointed (S₊∙ 12))
        (isConnectedFunSubtr 20 4 _ (isConnectedσ 11 {A = S₊∙ 12} (sphereConnected 12))))
      (isConnectedFunSubtr 19 3 _ (isConnectedσ 10 {A = S₊∙ 11} (sphereConnected 11)))

  module At (h : Cup.James) (p : Cup.Agreement encode u h) where
    open SixthFibre.On h p using (module D; module G; module F; connected)
    module L = JamesInvariant.Loop.On h
    δ = boundary h
    k = δ ∘∙ bottom
    include = G.A→B 17
    adj = fst (Source.adj 17)

    abstract
      square : (x : fst A) → fst E₆ x ≡ Iso.fun adj (fst (F.fib→A 17) (fst include x))
      square = S.elim (λ _ → S.isSetPathImplicit) λ f →
        cong ∣_∣₂ (bot□ {A = S₊∙ 6} 17 f)
        ∙ cong (Iso.fun adj) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      mono : {x y : fst A} → fst include x ≡ fst include y → x ≡ y
      mono = isInjective→isMono include λ x e →
        T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
          ∙ cong (fst (G.fib→A 17)) (isContr→isProp (SixthFibreGap.At.fibre h p) v (1π' 18))
          ∙ pres1 (snd (G.fib→A 17)) }) (G.Ker-A→B⊂Im-fib→A 17 x e)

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
        (z : π' 18 (S₊∙ 11)) → fst include (fst (π'∘∙Hom 17 w) z) ≡
          fst (π'∘∙Hom 17 δ) (fst (π'∘∙Hom 17 bottom) z)
      compare w t = S.elim (λ _ → S.isSetPathImplicit) λ z →
        cong ∣_∣₂ (sym (∘∙-assoc D.j w z)) ∙ cong (S.map (_∘∙ z)) t
          ∙ cong ∣_∣₂ (∘∙-assoc δ bottom z)

      death : (w : S₊∙ 11 →∙ S₊∙ 6) → ∣ D.j ∘∙ w ∣₂ ≡ ∣ k ∣₂ → isInKer W.E ∣ w ∣₂
      death w t = cong ∣_∣₂ (bot□ {A = S₊∙ 6} 10 w)
        ∙ cong (fst (Source.up 10)) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl)
          ∙ cong (fst (F.fib→A 10)) t ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))
        ∙ pres1 (snd (Source.up 10))

      reduce : (w : S₊∙ 11 →∙ S₊∙ 6) → isInKer W.E ∣ w ∣₂ →
        (z : π' 18 (S₊∙ 11)) → isInIm attaching (fst (π'∘∙Hom 17 w) z)
      reduce w e = S.elim (λ _ → isProp→isSet T.squash₁) λ z →
        let f = StableRight.precompose 7 2 z (S₊∙ 6) in
        T.map (λ { (n , q) → (n ℤ[ Stem.G 7 2 ]· ∣ z ∣₂) ,
          homPresℤ· attaching ∣ z ∣₂ n ∙ sym (homPresℤ· f W.square n) ∙ cong (fst f) q })
          (W.kernel→multiple ∣ w ∣₂ e)

      trace : (x : fst A) → isInKer E₆ x → isInIm attaching x
      trace x e = T.rec2 T.squash₁ (λ { (w , t) (v , r) → T.rec T.squash₁
        (λ { (z , s) → subst (isInIm attaching)
          (mono (compare w t z ∙ cong (fst (π'∘∙Hom 17 δ)) s ∙ r)) (reduce w (death w t) z) })
        (post-surjective 17 bottom connected-bottom (ST.map (On.At.down (Ω (S₊∙ 13)) 17) v)) }) choose
        (L.At.exact-next 17 (fst include x)
          (sym (Iso.ret adj _) ∙ cong (Iso.inv adj) (sym (square x) ∙ e) ∙ pres1 (snd (Source.down 17))))

abstract
  trace : (x : fst A) → isInKer E₆ x → isInIm attaching x
  trace x e = T.rec T.squash₁ (λ { (h , p) → At.trace h p x e }) (Cup.extension encode one u letter)
