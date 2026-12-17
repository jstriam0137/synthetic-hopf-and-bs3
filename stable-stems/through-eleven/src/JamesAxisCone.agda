{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesAxisCone where

-- The relative class survives the actual third cell. Use excision
-- after applying the mixed pairing, where the target is sufficiently
-- connected. No spherical lifting theorem for the original kernel
-- in dimension fourteen is required.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isInKer; isMono)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfKernel.AttachmentKernel using (post-injective)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.BoundExhaustion using (exhausts)
open import StableStems.Third using (third-stem)
import StemSeven.JamesReading as J
import StemSeven.JamesBoundary as B
import StemSeven.JamesLift as Lift
import StemSeven.JamesBottomCollapse as R
open import StemSeven.JamesBottomCover using (spherical-cover; cover-onto)
open import FiveImage using (q; ν₁₁; Fibre; sphere)
open import JamesSphericalPair using (X; Z; unit; Quiet; split)
open import JamesRelativeAxis using (V; W; w; forget)
open import JamesAxisKernel using (outside; attaching)
open import FibreConeExcision using (module Axis)

cone : Pointed₀
cone = P.cofib (fst B.third-attaching) , P.inr (pt J.stage)
include : J.stage →∙ cone
include = P.inr , refl

private
  module A = Axis 13 11 4 refl {A = X} {X = J.stage} {Z = Z} {B = S₊ 8}
    (fst J.collapse) (sphereConnected 11)
    (isConnectedSubtr 5 3 (isConnectedPath 8 (sphereConnected 8) _ _))

  abstract
    connected : isConnectedFun 16 (fst unit)
    connected = isConnectedComp (fst (Ω→ (toSuspPointed (S₊∙ 12)))) (fst (toSuspPointed X)) 16
      (isConnectedΩ→ 16 (toSuspPointed (S₊∙ 12))
        (isConnectedFunSubtr 17 7 _ (isConnectedσ 11 {A = S₊∙ 12} (sphereConnected 12))))
      (isConnectedFunSubtr 16 6 _ (isConnectedσ 10 {A = S₊∙ 11} (sphereConnected 11)))

    enough : (h : X →∙ Z) → isConnectedFun 5 (fst h)
    enough h = isConnectedFunCancel' (fst h) (λ _ → tt) 5
      (isConnected→isConnectedFun 6 (isConnectedSubtr 6 6
        (isConnectedPath 12 (isConnectedPath 13 (sphereConnected 13) _ _) _ _)))
      (isConnected→isConnectedFun 5 (isConnectedSubtr 5 7 (sphereConnected 11)))

    factor : (d : X →∙ R.C) → T.∥ Σ[ c ∈ (X →∙ X) ] (spherical-cover ∘∙ c ≡ d) ∥₁
    factor d = T.rec T.squash₁ (λ { (v , t) → choose v t }) (cover-onto ∣ d ∣₂)
      where
      choose : (v : π' 11 X) → fst (π'∘∙Hom 10 spherical-cover) v ≡ ∣ d ∣₂ →
        T.∥ Σ[ c ∈ (X →∙ X) ] (spherical-cover ∘∙ c ≡ d) ∥₁
      choose = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → T.squash₁))) λ c p →
        T.map (c ,_) (Iso.fun ST.PathIdTrunc₀Iso p)

    compose : {U V D : Pointed₀} (f : V →∙ D) (g : U →∙ V) (x : π' 14 U) →
      fst (π'∘∙Hom 13 (f ∘∙ g)) x ≡ fst (π'∘∙Hom 13 f) (fst (π'∘∙Hom 13 g) x)
    compose f g = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂ (∘∙-assoc f g u)

  module Test (v : X →∙ R.C) (l : R.C →∙ Z) (eq : l ∘∙ v ≡ unit) (quiet : Quiet l) where
    test = π'∘∙Hom 13 l
    total = compGroupHom sphere test
    r = l ∘∙ R.quote-bottom
    one = π'∘∙Hom 13 unit
    enum = fst (third-stem 6)

    -- The composite along v is injective by Freudenthal. Writing v
    -- through the spherical cover gives an injective self-map of the
    -- 24-element third stem, so every spherical class is tested.
    module Via (c : X →∙ X) (p : spherical-cover ∘∙ c ≡ v) where
      action = π'∘∙Hom 13 c
      family : Fin 24 → fst V
      family i = fst action (fst enum i)
      abstract
        check : (x : fst V) → fst total (fst action x) ≡ fst one x
        check x = cong (fst test) (sym (compose spherical-cover c x)
          ∙ cong (λ g → fst (π'∘∙Hom 13 g) x) p)
          ∙ sym (compose l v x) ∙ cong (λ g → fst (π'∘∙Hom 13 g) x) eq

        cancel : {x y : fst V} → fst total (fst action x) ≡ fst total (fst action y) → x ≡ y
        cancel {x} {y} q = isInjective→isMono one (post-injective 13 unit connected)
          {x = x} {y = y} (sym (check x) ∙ q ∙ check y)

        inject : {i j : Fin 24} → family i ≡ family j → i ≡ j
        inject {i} {j} q = sym (retEq enum i)
          ∙ cong (invEq enum) (cancel {fst enum i} {fst enum j} (cong (fst total) q)) ∙ retEq enum j

        mono : isMono total
        mono {x} {y} h = T.rec2 (ST.squash₂ _ _) (λ { (i , a) (j , b) →
          sym a ∙ cong (fst action) (cancel {fst enum i} {fst enum j}
            (cong (fst total) a ∙ h ∙ cong (fst total) (sym b))) ∙ b })
          (exhausts (Chart.bound 23 V (third-stem 6)) family inject x)
          (exhausts (Chart.bound 23 V (third-stem 6)) family inject y)

    abstract
      mono : isMono total
      mono {x} {y} t = T.rec (ST.squash₂ _ _) (λ { (c , p) → Via.mono c p {x} {y} t }) (factor v)

    module Lifted (f : X →∙ J.Q.fib) (over : Lift.project ∘∙ f ≡ B.third-attaching) where
      module E = A.With f r quiet (enough (r ∘∙ f))
      module K = E.Along (fst B.third-attaching) (λ x i → fst (over i) x)
      g = π'∘∙Hom 13 f
      marked = pos 16 ℤ[ V ]· ∣ ν₁₁ ∣₂

      abstract
        projected : (b : fst V) → fst forget (fst g b) ≡ fst attaching b
        projected b = sym (compose Lift.project f b) ∙ cong (λ a → fst (π'∘∙Hom 13 a) b) over

        reflect : (b : fst V) → fst test (fst q (fst g b)) ≡ fst test w → fst q (fst g b) ≡ w
        reflect b t = T.rec (ST.squash₂ _ _) (λ { (c , p) →
          let s = sym (compose spherical-cover c b) ∙ cong (λ a → fst (π'∘∙Hom 13 a) b) p
                ∙ compose R.quote-bottom f b
              u = homPresℤ· sphere ∣ ν₁₁ ∣₂ (pos 16)
          in sym s ∙ cong (fst sphere) (mono {fst (π'∘∙Hom 13 c) b} {marked}
              (cong (fst test) s ∙ t ∙ cong (fst test) (sym u))) ∙ u }) (factor (R.quote-bottom ∘∙ f))

        detect : (x : fst Fibre) → fst q x ≡ w → ¬ isInKer (π'∘∙Hom 13 include) (fst forget x)
        detect x p null = T.rec isProp⊥ (λ { (b , t) →
          outside (fst g b) (reflect b
            (sym (compose l R.quote-bottom (fst g b)) ∙ sym (compose r f b) ∙ t
              ∙ compose l R.quote-bottom x ∙ cong (fst test) p))
            T.∣ b , sym (projected b) ∣₁ }) (K.kernel x null)

abstract
  survives : (x : fst Fibre) → fst q x ≡ w → ¬ isInKer (π'∘∙Hom 13 include) (fst forget x)
  survives x p null = T.rec2 isProp⊥ (λ { (f , a , _) (v , l , eq , t) →
    Test.Lifted.detect v l eq t f a x p null }) Lift.pointed-attaching-lift split
