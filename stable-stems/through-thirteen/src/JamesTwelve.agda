{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesTwelve where

-- The relative retraction from ElevenBottom also works one cell
-- lower. The kernel in degree twelve is covered by π₁₂S¹¹.
-- A relative retraction as in JamesConeExtension, now at the apex
-- basepoint. It transfers kernel estimates in any degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import HopfKernel.AttachmentKernel using (post-injective)
open import StemSeven.JamesDimension using
  (module Stage; Dimension; dim-stage₂; dim-seam₃; dim-sphere; section-connectivity)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import StemSeven.JamesBoundary as B
import StemSeven.JamesReading as J
import StemSeven.JamesFiniteNull as N
import StemSeven.JamesFinite as F
import StemSeven.JamesCover as E
import FibreExtension

open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import ThirdConeKernel using (incl)

private
  open Dim using (weaken)

  product : Dimension 12 (S₊ 4 × Stage.𝕁 2)
  product R c = T.map (λ f z → f (fst z) (snd z))
    (dim-sphere (λ x → (y : Stage.𝕁 2) → R (x , y))
      (λ x → section-connectivity 8 dim-stage₂ 5 (λ y → R (x , y)) (λ y → c (x , y))))

  abstract
    dim-three : Dimension 12 (typ F.three)
    dim-three = Dim.along-equiv (invEquiv (Stage.𝕁ₙ₊₂≃Pushout 1))
      (Dim.pushout 11 _ _ (weaken (weaken (weaken dim-seam₃))) product
        (weaken (weaken (weaken (weaken dim-stage₂)))))

    dim-two : Dimension 11 (typ J.stage)
    dim-two = Dim.along-equiv (invEquiv B.Two.C≃J₂)
      (weaken (weaken (weaken dim-stage₂)))

    connected : isConnected 2 (typ F.three)
    connected = connectedFunPresConnected 2
      (isConnectedSubtr 2 3 (isConnectedPath 5 (sphereConnected 5) _ _))
      (isConnectedFunSubtr 2 14 _ F.read-three-connected)

    stage : isConnectedFun 12 (fst N.include)
    stage = isConnectedComp _ _ 12 (Stage.isConnectedIncl 4 (sphereConnected 4) 2)
      (isEquiv→isConnected _ (snd B.Two.C≃J₂) 12)

  module Extend = FibreExtension.Across.At 12 (fst N.include) stage (pt F.three)
    connected (fst E.pointed-cover) E.pointed-cover-connected (fst incl)
    (P.inl tt) (λ s → sym (P.push s))

  based : {X Y : Pointed₀} (f : X →∙ Y) (y : typ Y) →
    (fst f ≡ (λ _ → y)) → f ≡ const∙ X Y
  based {X} {Y} (g , p) y h = J (λ u _ → (q : u (pt X) ≡ pt Y) → (u , q) ≡ const∙ X Y)
    (λ q i → (λ _ → q i) , λ j → q (i ∨ j)) (sym h) p

abstract
  descend : (n : ℕ) (x : π' (suc n) J.stage) → isInKer (π'∘∙Hom n N.include) x →
    isInKer (π'∘∙Hom n incl) x
  descend n = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _))) λ u z →
    T.rec2 (ST.squash₂ _ _) (λ { (r , e) h → cong ST.∣_∣₂
      (based (incl ∘∙ u) (r (pt F.three)) (funExt λ s →
        sym (e (fst u s)) ∙ cong r (λ j → fst (h j) s))) })
      (Extend.extend refl dim-two dim-three) (Iso.fun ST.PathIdTrunc₀Iso z)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import SevenFibreHopf using (module Adj)
open import StemSeven.Cyclic120 using (module Chart)
open import LowClassification using (thirteen-five)
open import StableStems.ClassicalLow using (first)
open import StemThree.TwoPrimaryReadout using (multiply)
import FibreConeExcision as Ex
open IsGroupHom

G = π'Gr 11 J.stage
private
  module U = Adj (S₊∙ 4) 11
  D = π'Gr 11 (Ω (S₊∙ 5))
  read = π'∘∙Hom 11 J.read-word
  i = π'∘∙Hom 11 N.include
  g = π'∘∙Hom 11 F.read-three
  h = π'∘∙Hom 11 B.third-attaching

  abstract
    connected-four : isConnected 4 (typ J.stage)
    connected-four = connectedFunPresConnected 4 {f = fst J.read-word}
      (isConnectedSubtr 4 1 (isConnectedPath 5 (sphereConnected 5) _ _))
      (isConnectedFunSubtr 4 8 _ J.M.read-connected)

    high : isConnectedFun 3 (fst B.third-attaching)
    high = isConnectedFunCancel' (fst B.third-attaching) (λ _ → tt) 3
      (isConnected→isConnectedFun _ connected-four)
      (isConnected→isConnectedFun _ (isConnectedSubtr 3 9 (sphereConnected 11)))

    torsion : (x : fst D) → pos 2 ℤ[ D ]· x ≡ 1π' 12
    torsion x = isoFunInjective (fst U.adj) _ _ (homPresℤ· U.up x (pos 2)
      ∙ Chart.period 1 (π'Gr 12 (S₊∙ 5)) thirteen-five (fst U.up x) ∙ sym (pres1 (snd U.up)))

    agrees : (x : fst G) → fst read x ≡ fst g (fst i x)
    agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
      (cong (_∘∙ f) (sym N.read-agrees) ∙ ∘∙-assoc F.read-three N.include f)

  module C = Ex.Attachment 11 11 2 refl (sphereConnected 11) B.third-attaching high

  abstract
    kernel : (x : fst G) → isInKer read x → pos 2 ℤ[ G ]· x ≡ 1π' 12
    kernel x p = T.rec (ST.squash₂ _ _) (λ { (v , t) → cong (pos 2 ℤ[ G ]·_) (sym t)
      ∙ sym (homPresℤ· h v (pos 2)) ∙ cong (fst h) (Chart.period 1 (π'Gr 11 (S₊∙ 11)) (first 8) v)
      ∙ pres1 (snd h) }) (C.kernel x (descend 11 x (post-injective 11 F.read-three
        (isConnectedFunSubtr 14 2 _ F.read-three-connected) _ (sym (agrees x) ∙ p))))

abstract
  four : (x : fst G) → pos 4 ℤ[ G ]· x ≡ 1π' 12
  four x = multiply G x 2 2 ∙ kernel _ (homPresℤ· read x (pos 2) ∙ torsion (fst read x))
