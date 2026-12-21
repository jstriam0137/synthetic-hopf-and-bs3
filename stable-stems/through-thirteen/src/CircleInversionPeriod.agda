{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleInversionPeriod where

-- The only possible odd contribution to the image in Cν was the
-- pair of incidence six. Inversion removes that contribution.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEquiv; compEquiv; idEquiv)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; suspFun)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.NineRunExcision using (up; compose; quotient)
open import StemSeven.PairCollapse using (pair)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.FiniteFamilyBound
open import StemThree.TwoPrimaryReadout using (multiply)
open import SevenIncidence using (Long)
open import EightIncidence using (Model; stages)
open import NuConeExact using (Cν; inc; Cone; bottom)
open import CircleLayer using (S)
open import ScaledExcision using (move; trivial)
open import CircleOddImage using (period)
open import ConePairClearance using (natural)
open import CircleInversionSign using (eval)
import CircleInversionLift
import CircleInversionAt
import CircleStableImage as Source
import CircleFourth as Four
import CircleAssembly
import CircleEvenFactors as Even
import CirclePairBounds as B
import ConeOddImage
import CircleOddImage
import LongCircleTest
import LongMoorePairs as Old
import SuspendedClasses
open IsGroupHom

private
  abstract
    lift-multiple : {A B C : Group₀} (i : GroupHom A B) (q : GroupHom B C)
      (exact : (x : fst B) → isInKer q x → isInIm i x) (m : ℕ) →
      ImageBound 1 (pos m ℤ[ C ]·_) → (x : fst B) → isInIm i (pos m ℤ[ B ]· x)
    lift-multiple {C = C} i q exact m h x = exact _ (homPresℤ· q x (pos m)
      ∙ period (idGroupHom {G = C}) m h _)

module On (s : Model) where
  open Model s using (earlier; a₁₅)
  open Long earlier using (a₁₂; a₁₃; a₁₄)
  open CircleAssembly.On s using (module A₅; module A₆; module A₇; module A₈)
  module R = Source.On.R s
  module L = CircleInversionLift.On s
  module D = CircleInversionAt.On s A₅.next A₆.next inc
  module Full = LongCircleTest.At s
  G₇ = π'Gr 27 (S A₇.B)
  G₈ = π'Gr 27 (S A₈.B)
  i₇ = π'∘∙Hom 27 A₇.i
  i₈ = π'∘∙Hom 27 A₈.i
  f = π'∘∙Hom 27 (inc ∘∙ R.f)

  private
    abstract
      five : D.Low 64
      five u x = homPresℤ· (π'∘∙Hom 27 u) x (pos 64)
        ∙ period (π'∘∙Hom 27 u) 64
          (image-via _ (fst (π'∘∙Hom 27 u) ∘ (pos 64 ℤ[ π'Gr 27 (S A₅.B) ]·_))
            (λ v → T.∣ v , homPresℤ· (π'∘∙Hom 27 u) v (pos 64) ∣₁) (ConeOddImage.On.five s u)) x

      restriction : fst R.f ∘ fst A₈.i ∘ fst A₇.i ≡ fst D.f
      restriction = cong (fst R.f ∘_) (sym (compose 13 A₈.f A₇.f))
        ∙ cong (_∘ up 13 (A₈.f ∘ A₇.f)) (cong (up 12) (funExt λ
          { north → refl ; south → refl ; (merid x i) → refl }))
        ∙ sym (compose 12 (eval ∘ suspFun Full.project) (suspFun (A₈.f ∘ A₇.f)))
        ∙ cong (λ z → up 12 (eval ∘ z)) (sym (compose 1 Full.project (A₈.f ∘ A₇.f)))

      compare : (x : fst D.G) → fst f (fst i₈ (fst i₇ x)) ≡ fst D.sent x
      compare = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ST.∣_∣₂ (∘∙-assoc inc R.f (A₈.i ∘∙ (A₇.i ∘∙ u)))
        ∙ cong (fst bottom) (SuspendedClasses.pointed (isConnectedSubtr 3 13 (sphereConnected 15))
          (R.f ∘∙ (A₈.i ∘∙ (A₇.i ∘∙ u))) (D.f ∘∙ u) (cong (_∘ fst u) restriction))
        ∙ cong ST.∣_∣₂ (sym (∘∙-assoc inc D.f u))

      seven : (x : fst G₇) → isInIm i₇ x
      seven x = T.map (λ { (v , t) → v , t ∙ GroupStr.·IdR (snd G₇) x })
        (lift-multiple i₇ (π'∘∙Hom 27 A₇.E.j) A₇.E.kernel 1
          (move A₇.Y (compEquiv (quotient 13 A₇.f (pair a₁₂ a₁₃)) (invEquiv (quotient 13 A₇.g (idEquiv _))))
            (isConnectedSubtr 2 3 (Old.bottom 21 (up 13 A₇.g)))
            (trivial (π'Gr 27 A₇.Y) (B.Seven.bound A₇.g (Long.pointed earlier))) (pt A₇.E.Y)) x)

      eight : (x : fst G₈) → isInIm i₈ (pos 8 ℤ[ G₈ ]· x)
      eight = lift-multiple i₈ (π'∘∙Hom 27 A₈.E.j) A₈.E.kernel 8
        (move A₈.Y (compEquiv (quotient 13 A₈.f (pair a₁₄ a₁₅)) (invEquiv (quotient 13 A₈.g (idEquiv _))))
          (isConnectedSubtr 2 3 (Old.bottom 23 (up 13 A₈.g)))
          (Even.eight A₈.g (Model.pointed s)) (pt A₈.E.Y))

      clear : (x : fst G₈) → pos 1024 ℤ[ Cone ]· fst f x ≡ 1π' 28
      clear x = T.rec (ST.squash₂ _ _) (λ { (v , t) →
        T.rec (ST.squash₂ _ _) (λ { (u , e) →
          multiply Cone (fst f x) 128 8 ∙ cong (pos 128 ℤ[ Cone ]·_)
            (sym (homPresℤ· f x (pos 8))
             ∙ cong (fst f) (sym t ∙ cong (fst i₈) (sym e)) ∙ compare u)
          ∙ sym (homPresℤ· D.sent u (pos 128)) ∙ D.two 64 five u }) (seven v) }) (eight x)

  abstract
    image : (x : fst Source.G) → pos 1024 ℤ[ Cone ]· fst Four.low x ≡ 1π' 28
    image x = T.rec (ST.squash₂ _ _) (λ { (v , t) → cong (pos 1024 ℤ[ Cone ]·_)
      (cong (fst bottom) (sym t) ∙ natural R.f inc v) ∙ clear v }) (R.factors x)

abstract
  low : (x : fst Source.G) → pos 256 ℤ[ Cone ]· fst Four.low x ≡ 1π' 28
  low x = T.rec (ST.squash₂ _ _) (λ s → sym (snd (inverse 9 4 7 3 refl) Cone y
      (sym (multiply Cone (fst Four.low x) 9 256)
        ∙ sym (homPresℤ· bottom (fst Source.E x) (pos 2304))
        ∙ cong (fst bottom) (CircleOddImage.exponent x) ∙ pres1 (snd bottom)))
      ∙ cong (pos 7 ℤ[ Cone ]·_) (sym (multiply Cone (fst Four.low x) 4 256) ∙ On.image s x)
      ∙ rUnitℤ· Cone (pos 7)) stages
    where
    y : fst Cone
    y = pos 256 ℤ[ Cone ]· fst Four.low x

  fourth : (x : fst Four.G) → pos 256 ℤ[ Cone ]· fst Four.test x ≡ 1π' 28
  fourth x = cong (pos 256 ℤ[ Cone ]·_) (Four.compare x) ∙ low (Four.project x)
