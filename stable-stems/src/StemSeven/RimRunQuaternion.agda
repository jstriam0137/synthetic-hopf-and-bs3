{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.RimRunQuaternion where

-- The quaternionic summand in π₉(S⁴) survives one suspension.
-- The complementary summand contains the entire kernel.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfStable.Connectivity using (connected-pi'-contractible)
open import HopfLiftDesuspension using (suspend-composite-at)
open import StemSeven.SquareTests using (η²; η₈)
open import StemSeven.LowerRims using (module A; module B)
open import StemSeven.JamesEta using (η₆; η₇; wη; module W₄)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.RimRunSquare using (four-square; cases)
import StemSeven.JamesFibre as F
import StemSeven.JamesCoordinates as J
import StemSeven.JamesCorrection as D

pre : π' 7 (S₊∙ 3) → π' 8 (S₊∙ 3)
pre = ST.map (_∘∙ η₇)
more : π' 8 (S₊∙ 4) → π' 9 (S₊∙ 4)
more = ST.map (_∘∙ η₈)

module On (q : Map) (s : Chart q) where
  module U = J.On q s 7
  module V = J.On q s 6
  module M = D.On q s
  module Q = U.Q
  post = Q.A→B 8
  composite = compGroupHom post A.E
  a = M.a
  product = pre (D.precompose a)

  private
    e = F.On.chart q s
    change = fst (π'Iso 8 e)
    proj : Q.fib →∙ S₊∙ 7
    proj = fst , refl
    incl = Q.fib→A 8
    open IsGroupHom

    abstract
      small : isContr (π' 3 (S₊∙ 7))
      small = connected-pi'-contractible {A = S₊∙ 7} 2 (isConnectedSubtr 5 3 (sphereConnected 7))

      on-sphere : (u : π' 9 (S₊∙ 3)) → isInKer incl (fst change u)
      on-sphere = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ST.∣_∣₂ (sym (∘∙-assoc proj (≃∙map e) f))
        ∙ cong (ST.map (_∘∙ f)) (isContr→isProp small ST.∣ proj ∘∙ ≃∙map e ∣₂ (1π' 3))
        ∙ cong ST.∣_∣₂ (ΣPathP (refl , sym (rUnit refl)))

      null : (x : π' 9 Q.fib) → isInKer incl x
      null x = cong (fst incl) (sym (secEq change x)) ∙ on-sphere (invEq change x)

      lift-product : (x : π' 7 (S₊∙ 3)) → more (fst V.E x) ≡ fst U.E (pre x)
      lift-product = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ST.∣_∣₂ (sym (suspend-composite-at 6 7 f η₇))

  abstract
    post-mono : isInjective post
    post-mono x p = T.rec (ST.squash₂ _ _) (λ { (u , r) → sym r ∙ null u })
      (Q.Ker-A→B⊂Im-fib→A 8 x p)

    square : ST.∣ W₄.w ∘∙ η² ∣₂ ≡ fst U.E product
    square = cong ST.∣_∣₂ (sym (∘∙-assoc W₄.w η₇ η₈))
      ∙ cong more M.correction ∙ lift-product (D.precompose a)

    column : fst B.column ST.∣ η² ∣₂ ≡ fst U.E product
    column = four-square ∙ square

    intersection : (x : π' 9 (S₊∙ 7)) → (z : π' 8 (S₊∙ 3)) →
      fst post x ≡ fst U.E z → x ≡ 1π' 9
    intersection x z r = post-mono x (r ∙ cong (fst U.E)
      (U.injective z (Q.Im-A→B⊂Ker-B→fib 7 _ T.∣ x , r ∣₁)) ∙ pres1 (snd U.E))

    survives : isInjective composite
    survives x p = T.rec (ST.squash₂ _ _)
      (λ { (inl r) → post-mono x r ; (inr r) → intersection x product (r ∙ square) })
      (cases (fst post x) p)
