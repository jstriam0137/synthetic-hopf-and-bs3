{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenThirdLower where

-- Six small pointwise powers kill the quotient through the eighth
-- dimension. The second power on the incidence-three pair is only
-- a double, since π₇(S³) has exponent 2.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (_·_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnected→isConnectedFun; inrConnected; isConnectedSubtr; isConnectedFun; isConnectedFunSubtr; isConnectedComp)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
import StemSeven.MooreJamesCell
open import StemSeven.ProjectiveExtension using (L; power; module Sphere)
open import StemSeven.SphereAction using (scale; module Read)
open import StemSeven.PairCollapse using (pair; inc)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.EnhancedChain using (Enhanced)
open import SevenIncidence using (Long)
open import EightIncidence using (Model)
import StemSeven.InitialDegree as Initial
open import MooreLoopPower using (Kills; module Layer)
import MooreLoopPower as M
open import CircleReach using (module From)
import FourteenThirdCircle as Circle
import FourteenThirdUpper as Upper
import NineIncidence as Nine
import CofibreTower as Tower
open Circle using (G)
open IsGroupHom

a = power 2 ∘ power 2
b = power 2 ∘ power 3
c = power 4 ∘ power 4
w = c ∘ b ∘ a

private
  module Calculate (X : Type₀) (h : X → L) (bound : (x : X) → Exponent 10 (π'Gr 15 (X , x))) where
    abstract
      small : (v : S₊ 16 → X) → Sphere.Null 15 (h ∘ v) 10
      small v = cong (pos 10 ℤ[ G ]·_) (A.natural u) ∙ sym (homPresℤ· A.read S.∣ u ∣₂ (pos 10))
        ∙ cong (fst A.read) (bound (pt Y) _) ∙ pres1 (snd A.read)
        where
        Y : Pointed₀
        Y = X , v (ptSn 16)
        module A = Read.Along 15 Y h
        u : S₊∙ 16 →∙ Y
        u = v , refl

W : fst G → fst G
W x = pos 4 ℤ[ G ]· (pos 4 ℤ[ G ]· (pos 2 ℤ[ G ]· (pos 3 ℤ[ G ]·
     (pos 2 ℤ[ G ]· (pos 2 ℤ[ G ]· x)))))

abstract
  scales : (v : S₊ 16 → L) → Sphere.value 15 (w ∘ v) ≡ W (Sphere.value 15 v)
  scales v =
    scale 15 4 (power 4 ∘ b ∘ a ∘ v) ∙ cong (pos 4 ℤ[ G ]·_)
    (scale 15 4 (b ∘ a ∘ v) ∙ cong (pos 4 ℤ[ G ]·_)
    (scale 15 2 (power 3 ∘ a ∘ v) ∙ cong (pos 2 ℤ[ G ]·_)
    (scale 15 3 (a ∘ v) ∙ cong (pos 3 ℤ[ G ]·_)
    (scale 15 2 (power 2 ∘ v) ∙ cong (pos 2 ℤ[ G ]·_) (scale 15 2 v)))))

module On (s : Nine.Model) where
  module A = Circle.On s
  module D = Upper.On s using (Z; connected-quotient; j)
  open Nine.Model s using (previous)
  open Model previous using (earlier)
  open Long earlier using (e)
  open Enhanced e using (a₃; a₄; a₅; a₆; a₇)
  open A using (module B₃; module B₄; module A₄; module A₈)
  abstract
    two : Kills a (P.cofib a₃)
    two = M.On.move 2 1 a₃ (Initial.On.pointed e) a (M.On.square 2 2)

    three : Exponent 2 (π'Gr 6 (S₊∙ 3)) → Kills b (P.cofib B₃.f)
    three t = subst (Kills b) (sym (ua (pair a₄ a₅)))
      (M.On.move 4 2 (StemSeven.PairCollapse.collapse ∘ a₅) A.M.degree₃ b (M.On.by-top 4 3 2 t))

    four : Kills c (P.cofib B₄.f)
    four = subst (Kills c) (sym (ua (pair a₆ a₇)))
      (M.On.move 6 3 (StemSeven.PairCollapse.collapse ∘ a₇) A.M.degree₄ c (M.On.square 6 4))

    low : Exponent 2 (π'Gr 6 (S₊∙ 3)) → Kills w A₄.B
    low t = Layer.combine B₄.f c (b ∘ a) (Layer.combine B₃.f b a two (three t)) four

  from-eight : A₈.B → StemSeven.MooreJamesCell.R
  from-eight = Model.read previous ∘ inc (Model.a₁₆ previous)
  evaluate : A₈.B → L
  evaluate = fst ∘ from-eight

  module Bound (seven : Exponent 2 (π'Gr 6 (S₊∙ 3))) (high : Exponent 10 (π'Gr 15 D.Z)) where
    private module E = Layer D.j using (module Extension)
    abstract
      all : (y : typ D.Z) → Exponent 10 (π'Gr 15 (typ D.Z , y))
      all y = Tower.move 15 10 (typ D.Z , y) D.Z T.∣ idEquiv _ ∣₁
        (isConnectedSubtr 2 8 D.connected-quotient) high

      read-one : (u : S₊ 16 → A₈.B) (w : L → L) → M.Null (w ∘ evaluate ∘ D.j) →
        Sphere.Null 15 (w ∘ evaluate ∘ u) 10
      read-one u z = T.rec {A = ((y : A₄.B) → z (evaluate (D.j y)) ≡ refl)}
        {P = Sphere.Null 15 (z ∘ evaluate ∘ u) 10} (S.squash₂ _ _) (λ t →
          Calculate.small (typ D.Z) (E.Extension.factor (z ∘ evaluate) t) all (P.inr ∘ u))

      represent : (x : fst G) → T.∥ Σ[ v ∈ (S₊ 16 → A₈.B) ] Sphere.value 15 (evaluate ∘ v) ≡ x ∥₁
      represent = From.reach 13 from-eight
          (isConnectedComp (Model.read previous) (inc (Model.a₁₆ previous)) 17
            (isConnectedFunSubtr 17 1 _ (Model.connected previous))
            (inrConnected 17 (λ _ → tt) (Model.a₁₆ previous)
              (isConnected→isConnectedFun 17 (sphereConnected 16))))

      step : (x : fst G) (v : S₊ 16 → A₈.B) → Sphere.value 15 (evaluate ∘ v) ≡ x →
        pos 10 ℤ[ G ]· W x ≡ 1π' 17
      step x v t = cong (pos 10 ℤ[ G ]·_) (sym (scales (evaluate ∘ v) ∙ cong W t))
        ∙ read-one v w (low seven (evaluate ∘ D.j))

      exponent : (x : fst G) → pos 10 ℤ[ G ]· W x ≡ 1π' 17
      exponent x = T.rec {A = Σ[ v ∈ (S₊ 16 → A₈.B) ] Sphere.value 15 (evaluate ∘ v) ≡ x}
        {P = pos 10 ℤ[ G ]· W x ≡ 1π' 17} (S.squash₂ _ _)
        (λ { (v , t) → step x v t }) (represent x)
