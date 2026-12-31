{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthSquareLine where

-- The marked generator W₄η desuspends. It stays nonzero after
-- lifting the bottom inclusion to the fibre of the James map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; bot□)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import StemSeven.JamesEta using (wη; η₇; module W₄)
open import StemSeven.FourthStem using (q; chart)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import HopfLiftDesuspension using (suspend-composite-at)
open import ThreeByThree using (send; Period)
open import LowProducts using (η; η²)
open import StableSecond using (second-stem)
open import UnstableClient using (nine-three; eight-four)
open import FiveFibre using (James; Agreement)
open import SevenFibreHopf using (module Adj)
open import LoopDetection using (Mod)
open import FibreCohomology using (down)
import NineJamesDetection as Detection
import StemSeven.JamesCorrection as D
import FiveFibre as F
import FiveFibreCore
import FiveComparison
import ChangCorrection
import NineJamesFour as Four
import TodaFibreReflection as R
open IsGroupHom

j = toSuspPointed (S₊∙ 4)
w = W₄.w ∘∙ η₇
E = suspMapπ'Hom {A = S₊∙ 3} 6
Line = Σ[ v ∈ (S₊∙ 7 →∙ S₊∙ 3) ] ∣ suspMap 6 v ∣₂ ≡ wη

private
  module P = D.On q chart using (a; correction)
  module A = Adj (S₊∙ 4)
  H = π'Gr 7 (S₊∙ 4)
  U = π'Gr 8 (S₊∙ 3)
  a = D.precompose P.a
  E₄ = suspMapπ'Hom {A = S₊∙ 4} 7

  abstract
    even : (u : fst H) → Period 2 H u
    even = Four.Mark.exponent H (fst (fst eight-four) ((1 , tt) , (0 , tt))) (eight-four , refl)

    killed : isInKer E₄ wη
    killed = cong ∣_∣₂ (suspend-composite-at 6 7 W₄.w η₇)
      ∙ cong (S.map (_∘∙ suspMap 7 η₇)) W₄.square-suspends-to-zero
      ∙ cong ∣_∣₂ (ΣPathP (refl , sym (rUnit refl)))

abstract
  exists : T.∥ Line ∥₁
  exists = T.map (λ { (v , t) → v , cong (fst E) t ∙ sym P.correction })
    (S.elim {A = S₊∙ 7 →∙ S₊∙ 3}
      {B = λ x → T.∥ Σ[ v ∈ (S₊∙ 7 →∙ S₊∙ 3) ] ∣ v ∣₂ ≡ x ∥₁}
      (λ _ → isProp→isSet T.squash₁) (λ v → T.∣ v , refl ∣₁) a)

  below : (v : S₊∙ 7 →∙ S₊∙ 3) → ∣ v ∘∙ η² 3 ∣₂ ≡ 1π' 9
  below v = sym (snd (inverse 2 3 1 1 refl) U x p) ∙ GroupStr.·IdR (snd U) _
    ∙ Chart.period 2 U nine-three x
    where
    x : fst U
    x = ∣ v ∘∙ η² 3 ∣₂
    p : Period 2 U x
    p = send {n = 2} (π'∘∙Hom 8 v) ∣ η² 3 ∣₂ (Chart.period 1 _ (second-stem 3) ∣ η² 3 ∣₂)

  middle : ∣ w ∘∙ η² 4 ∣₂ ≡ 1π' 10
  middle = T.rec (S.squash₂ _ _) (λ { (v , t) → cong (S.map (_∘∙ η² 4)) (sym t)
    ∙ cong ∣_∣₂ (sym (suspend-composite-at 6 8 v (η² 3)))
    ∙ cong (fst (suspMapπ'Hom {A = S₊∙ 3} 8)) (below v)
    ∙ pres1 (snd (suspMapπ'Hom {A = S₊∙ 3} 8)) }) exists

  bottom : ∣ j ∘∙ w ∣₂ ≡ 1π' 8
  bottom = sym (Iso.ret (fst (A.adj 7)) ∣ j ∘∙ w ∣₂)
    ∙ cong (fst (A.down 7)) (sym (cong ∣_∣₂ (bot□ 7 w)) ∙ killed) ∙ pres1 (snd (A.down 7))

module On (h : James) (p : Agreement h) where
  module J = R.Along h j (F.On.bottom-null h p)
  module L = FiveFibreCore.Lifted h J.inclusion (λ _ → refl)
  private module G = π'LES J.inclusion

  private
    abstract
      acyclic : Mod 2 G.fib 8
      acyclic A k = down A 8 (down A 9 (down A 10 (down A 11 (down A 12
        (L.acyclic (FiveComparison.On.comparison h p) A k)))))

  abstract
    lives : ¬ (∣ J.inclusion ∘∙ w ∣₂ ≡ 1π' 8)
    lives zero = ChangCorrection.nonzero (T.rec (S.squash₂ _ _) (λ { (x , e) →
      T.rec (S.squash₂ _ _) (λ { (u , r) → sym e ∙ cong (fst (G.fib→A 7)) (sym r)
        ∙ homPresℤ· (G.fib→A 7) u (pos 2) ∙ even _ })
        (Detection.For.halves G.fib (isConnectedSubtr 4 3 L.connected) 5 acyclic x) })
      (G.Ker-A→B⊂Im-fib→A 7 wη zero))
