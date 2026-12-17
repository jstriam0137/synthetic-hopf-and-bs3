{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthImage where

private
  module BoundaryImage where
    -- Exactness with an actual pointed map from the loop space.
    -- This form keeps precomposition available at every degree.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.GroupoidLaws using (rUnit; assoc; rCancel; lUnit)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.HITs.Sn using (S₊∙)
    import Cubical.HITs.SetTruncation as S
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
    open import Cubical.Homotopy.Group.LES using (module π'LES)
    open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm)
    open import SuspendedClasses using (pointed)
    open S using (∣_∣₂)

    module Over {A B : Pointed₀} (f : A →∙ B)
      (c : isConnected 3 (typ (π'LES.fib f))) (b : isConnected 3 (typ B)) where
      module F = π'LES f

      δ : Ω B →∙ F.fib
      fst δ l = pt A , snd f ∙ l
      snd δ i = pt A , rUnit (snd f) (~ i)

      forget : F.fib →∙ A
      forget = fst , refl
      module At (n : ℕ) where
        X = S₊∙ (suc n)
        hit = isInIm (π'∘∙Hom n δ)
        private
          module Chosen (v : X →∙ F.fib) (p : forget ∘∙ v ≡ const∙ _ A) where
            P : I → Type₀
            P i = (x : typ X) → fst f (fst (p i) x) ≡ pt B
            q : PathP P (λ x → snd (fst v x)) (transport (λ i → P i) (λ x → snd (fst v x)))
            q = transport-filler (λ i → P i) (λ x → snd (fst v x))
            z : typ X → typ (Ω B)
            z x = sym (snd f) ∙ q i1 x
            agrees : (x : typ X) → fst δ (z x) ≡ fst v x
            agrees x = (λ i → pt A , (assoc (snd f) (sym (snd f)) (q i1 x)
              ∙ cong (_∙ q i1 x) (rCancel (snd f)) ∙ sym (lUnit (q i1 x))) i)
              ∙ λ i → fst (p (~ i)) x , q (~ i) x

            exists : hit ∣ v ∣₂
            exists = Tr.rec T.squash₁ (λ r → T.∣ ∣ z , r ∣₂ ,
              pointed c (δ ∘∙ (z , r)) v (funExt agrees) ∣₁)
              (fst (isConnectedPath 1 (isConnectedPath 2 b _ _) (z (pt X)) refl))

        abstract
          exact : (x : π' (suc n) F.fib) → isInKer (F.fib→A n) x → hit x
          exact = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁))
            (λ v p → T.rec T.squash₁ (Chosen.exists v) (Iso.fun S.PathIdTrunc₀Iso p))

-- A refinement of the exponent-two bound on the kernel of E₆.
-- Every member factors through an eleven-sphere. The comparison
-- with the second James fibre is needed one degree beyond its
-- ordinary connectivity range.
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
open import EleventhSixthKernel using (A; E₆)
import EleventhSixthKernel
import JamesCupLift
import SixthFibre
open S using (∣_∣₂)
open IsGroupHom
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import LowProducts using (module StableRight)
open import StableStems.Range using (module Stem)
import HopfKernel.Brunerie as Whitehead
module W = Whitehead.Critical 4
attaching = π'∘∙Hom 16 W.w

private
  module Cup = JamesCupLift.At 4
  bottom : S₊∙ 11 →∙ Ω (Ω (S₊∙ 13))
  bottom = Ω→ (toSuspPointed (S₊∙ 12)) ∘∙ toSuspPointed (S₊∙ 11)
  abstract
    connected-bottom : isConnectedFun 18 (fst bottom)
    connected-bottom = isConnectedComp _ _ 18
      (isConnectedΩ→ 18 (toSuspPointed (S₊∙ 12))
        (isConnectedFunSubtr 19 5 _ (isConnectedσ 11 {A = S₊∙ 12} (sphereConnected 12))))
      (isConnectedFunSubtr 18 4 _ (isConnectedσ 10 {A = S₊∙ 11} (sphereConnected 11)))

  module At (h : Cup.James) (p : Cup.Agreement encode u h) where
    open SixthFibre.On h p using (module D; module G; module F; connected)
    module B = BoundaryImage.Over h (isConnectedSubtr 3 4 D.first)
      (isConnectedSubtr 3 10 (isConnectedPath 13 (sphereConnected 13) _ _))
    k = B.δ ∘∙ bottom
    include = G.A→B 16
    adj = fst (Source.adj 16)

    abstract
      square : (x : fst A) → fst E₆ x ≡ Iso.fun adj (fst (F.fib→A 16) (fst include x))
      square = S.elim (λ _ → S.isSetPathImplicit) λ f →
        cong ∣_∣₂ (bot□ {A = S₊∙ 6} 16 f)
        ∙ cong (Iso.fun adj) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      mono : {x y : fst A} → fst include x ≡ fst include y → x ≡ y
      mono = isInjective→isMono include λ x e →
        T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
          ∙ cong (fst (G.fib→A 16)) (isContr→isProp (EleventhSixthKernel.On.fibre h p) v (1π' 17))
          ∙ pres1 (snd (G.fib→A 16)) }) (G.Ker-A→B⊂Im-fib→A 16 x e)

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
        (z : π' 17 (S₊∙ 11)) → fst include (fst (π'∘∙Hom 16 w) z) ≡
          fst (π'∘∙Hom 16 B.δ) (fst (π'∘∙Hom 16 bottom) z)
      compare w t = S.elim (λ _ → S.isSetPathImplicit) λ z →
        cong ∣_∣₂ (sym (∘∙-assoc D.j w z)) ∙ cong (S.map (_∘∙ z)) t
          ∙ cong ∣_∣₂ (∘∙-assoc B.δ bottom z)

      death : (w : S₊∙ 11 →∙ S₊∙ 6) → ∣ D.j ∘∙ w ∣₂ ≡ ∣ k ∣₂ → isInKer W.E ∣ w ∣₂
      death w t = cong ∣_∣₂ (bot□ {A = S₊∙ 6} 10 w)
        ∙ cong (fst (Source.up 10)) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl)
          ∙ cong (fst (F.fib→A 10)) t ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))
        ∙ pres1 (snd (Source.up 10))

      reduce : (w : S₊∙ 11 →∙ S₊∙ 6) → isInKer W.E ∣ w ∣₂ →
        (z : π' 17 (S₊∙ 11)) → isInIm attaching (fst (π'∘∙Hom 16 w) z)
      reduce w e = S.elim (λ _ → isProp→isSet T.squash₁) λ z →
        let f = StableRight.precompose 6 3 z (S₊∙ 6) in
        T.map (λ { (n , q) → (n ℤ[ Stem.G 6 3 ]· ∣ z ∣₂) ,
          homPresℤ· attaching ∣ z ∣₂ n ∙ sym (homPresℤ· f W.square n) ∙ cong (fst f) q })
          (W.kernel→multiple ∣ w ∣₂ e)

      trace : (x : fst A) → isInKer E₆ x → isInIm attaching x
      trace x e = T.rec2 T.squash₁ (λ { (w , t) (v , r) → T.rec T.squash₁
        (λ { (z , s) → subst (isInIm attaching)
          (mono (compare w t z ∙ cong (fst (π'∘∙Hom 16 B.δ)) s ∙ r)) (reduce w (death w t) z) })
        (post-surjective 16 bottom connected-bottom v) }) choose
        (B.At.exact 16 (fst include x)
          (sym (Iso.ret adj _) ∙ cong (Iso.inv adj) (sym (square x) ∙ e) ∙ pres1 (snd (Source.down 16))))

abstract
  trace : (x : fst A) → isInKer E₆ x → isInIm attaching x
  trace x e = T.rec T.squash₁ (λ { (h , p) → At.trace h p x e }) (Cup.extension encode one u letter)
