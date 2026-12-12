{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.NineRunEta where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import StemSeven.EnhancedChain using (Enhanced)

private
  module NineRunCoordinate where
    -- Correct the fourth-cell coordinate on X₅ using the odd incidence
    -- number of a₅. This extends its suspension across X₆.
    open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel)
    open import Cubical.Data.Int using (ℤ; abs; pos; abs→⊎)
    open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun; suspFun↑; suspFunComp)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc)
    open import FiveSphereFactor using (five-four-square)
    open import StemSeven.ThirdMap using (D; unit; Degree)
    open import StemSeven.PairCollapse using (inc; collapse)
    import StemSeven.MiddleDegree as Degree

    private
      G = π'Gr 4 (S₊∙ 4)
      module H = GroupStr (snd G)

      abstract
        odd : (d : ℤ) → abs d ≡ 3 → (x : fst G) → d ℤ[ G ]· x ≡ x
        odd d a x =
          let triple = cong (x H.·_) (cong (x H.·_) (H.·IdR x) ∙ five-four-square x) ∙ H.·IdR x
              same = sym (H.·IdR (H.inv x)) ∙ cong (H.inv x H.·_) (sym (five-four-square x))
                ∙ H.·Assoc _ _ _ ∙ cong (H._· x) (H.·InvL x) ∙ H.·IdL _
          in Cubical.Data.Sum.Base.rec
            (λ q → cong (_ℤ[ G ]· x) q ∙ triple)
            (λ q → cong (_ℤ[ G ]· x) q ∙ ℤ·-negsuc G 2 x ∙ cong H.inv triple ∙ same)
            (abs→⊎ d 3 a)

        invariant : (f : S₊∙ 5 →∙ S₊∙ 5) → Degree f → (g : S₊∙ 5 →∙ S₊∙ 4) →
          T.∥ fst g ∘ fst f ≡ fst g ∥₁
        invariant f (d , a , h) g =
          let k = π'∘∙Hom 4 g
          in T.map (cong fst) (Iso.fun (ST.PathIdTrunc₀Iso {a = g ∘∙ f} {b = g})
            (cong (fst k) h ∙ homPresℤ· k unit d
              ∙ cong (d ℤ[ G ]·_) (cong ST.∣_∣₂ (∘∙-idˡ g)) ∙ odd d a ST.∣ g ∣₂))

      loose : (x y : S₊ 4) → T.∥ x ≡ y ∥₁
      loose x y = Tr.rec T.squash₁ T.∣_∣₁
        (fst (isConnectedPath 1 (isConnectedSubtr 2 3 (sphereConnected 4)) x y))

    module On (e : Enhanced) where
      open Enhanced e hiding (r)
      module D' = Degree.On t r₆ e₆ r₈ e₈
      X₄ = P.cofib a₃
      X₅ = P.cofib a₄
      X₆ = P.cofib a₅
      i = inc a₅ ∘ inc a₄
      private
        v = r₄ ∘ a₅
        path : X₅ → Path (S₊ 5) north north
        path x = merid (r₄ x) ∙ sym (merid (v (collapse x)))

        module Extend (p : v ∘ D'.u ≡ v) where
          w : X₆ → Path (S₊ 5) north north
          w (P.inl _) = refl
          w (P.inr x) = path x
          w (P.push a j) = (sym (rCancel (merid (v a)))
            ∙ cong (λ z → merid (v a) ∙ sym (merid z)) (sym (funExt⁻ p a))) j

          r : Susp X₆ → S₊ 5
          r = suspFun↑ north w

          bottom : S₊ 4
          bottom = v south

          corrected : Susp X₄ → S₊ 5
          corrected = suspFun↑ north (λ x → merid (collapse x) ∙ sym (merid bottom))

          first : r ∘ suspFun i ≡ corrected
          first k north = north
          first k south = north
          first k (merid x j) = (merid (e₄ x k) ∙ sym (merid bottom)) j

          second : suspFun (collapse {u = a₃}) ≡ corrected
          second k north = north
          second k south = merid bottom (~ k)
          second k (merid x j) = compPath-filler (merid (collapse x)) (sym (merid bottom)) k j

      abstract
        coordinate : T.∥ Σ[ r ∈ (Susp X₆ → S₊ 5) ] r ∘ suspFun i ≡ suspFun (collapse {u = a₃}) ∥₁
        coordinate = T.rec T.squash₁ (λ { (p , d) →
          T.rec T.squash₁ (λ q → T.map
            (λ h → Extend.r h , Extend.first h ∙ sym (Extend.second h))
            (invariant (D'.u , p) d (v , q))) (loose (v (ptSn 5)) (ptSn 4)) }) D'.degree₃

-- A lift of η₇ forces the top coordinate of the attaching class
-- in the first pair to vanish. After one suspension Blakers–Massey
-- therefore gives a representative on the bottom sphere.
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as ⊥
open import Cubical.HITs.Susp using (north; south; merid; suspFun; suspFunConst; suspFunComp)
open import Cubical.Homotopy.Group.SuspensionMap using (isConnectedSuspMap; suspMapπ'Hom; suspMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfLiftDesuspension using (suspend-composite-at)
open import StemThree.SmallSphereBounds using (five-three-choice)
open import StemSeven.PairCollapse using (inc; collapse; module Under)
open import StemSeven.JamesEta using (η₆; η₇)
open import SuspendedEtaChain using (η₃; η₄; η₅)
open import StemSeven.EtaPre using (module With)
open import StemSeven.NineRunExcision using (Through; module BM)
import StemSeven.NineRunSplit as Split

import StemSeven.NineRunBottom as Bottom
import StemSeven.NineRunResult as Result

NonzeroCube : Type₀
NonzeroCube = ST.∣ η₅ ∘∙ (η₆ ∘∙ η₇) ∣₂ ≡ 1π' 8 → ⊥.⊥

private
  E = suspMapπ'Hom {A = S₊∙ 3} 4
  H = suspMapπ'Hom {A = S₊∙ 4} 5
  W : π' 6 (S₊∙ 4) → π' 8 (S₊∙ 5)
  W x = ST.map (_∘∙ η₇) (fst H x)
  abstract
    detect : NonzeroCube → (x : π' 6 (S₊∙ 4)) → W x ≡ 1π' 8 → x ≡ 1π' 6
    detect nz = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → ST.squash₂ _ _ _ _))
      λ f h → T.rec (ST.squash₂ _ _) (λ { (g , q) →
        T.rec (ST.squash₂ _ _) (λ
          { (inl r) → sym (cong ST.∣_∣₂ q) ∙ cong (fst E) r ∙ IsGroupHom.pres1 (snd E)
          ; (inr r) → ⊥.rec (nz
            (cong ST.∣_∣₂ (sym (∘∙-assoc η₅ η₆ η₇) ∙ cong (_∘∙ η₇)
              (sym (suspend-composite-at 4 5 η₄ η₅)
                 ∙ cong (suspMap 5) (sym (suspend-composite-at 3 4 η₃ η₄))))
            ∙ cong W (cong (fst E) (sym r) ∙ cong ST.∣_∣₂ q) ∙ h)) }) (five-three-choice ST.∣ g ∣₂) })
        (isConnectedSuc→isSurjection {n = 0} (isConnectedSuspMap 4 2) f)

    zero : NonzeroCube → (y : S₊ 6 → S₊ 4) (b : S₊ 5) →
      suspFun y ∘ fst η₇ ≡ (λ _ → b) → T.∥ y ≡ (λ _ → south) ∥₁
    zero nz y b h = Tr.rec T.squash₁ (λ p → Tr.rec T.squash₁ (λ q →
      let u : S₊∙ 6 →∙ S₊∙ 4
          u = y , p
          v = suspMap 5 u ∘∙ η₇
          kill : W ST.∣ u ∣₂ ≡ 1π' 8
          kill = cong ST.∣_∣₂ (constantPointed≡ v
            (cong (λ z → fst z ∘ fst η₇) (sym (With.to-normal u)) ∙ h ∙ funExt (λ _ → q)))
      in T.map (λ r → cong fst r ∙ funExt λ _ → merid (ptSn 3))
        (Iso.fun (ST.PathIdTrunc₀Iso {a = u} {b = const∙ _ _}) (detect nz _ kill)))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 4 (sphereConnected 5)) b (ptSn 5))))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 3 (sphereConnected 4)) (y (ptSn 6)) (ptSn 4)))

module Pair (a : S₊ 3 → S₊ 3) where
  i = inc a
  v = suspFun i
  private
    module M = BM 4 4 7 v (sphereConnected 4)
      (isConnectedSuspFun i 4 (inrConnected 4 (λ _ → tt) a
        (isConnected→isConnectedFun 4 (sphereConnected 3)))) (0 , refl)
  abstract
    bottom : (β : S₊ 6 → P.cofib a) → collapse ∘ β ≡ (λ _ → south) →
      Through 7 v (suspFun β)
    bottom β p = M.pull (suspFun β) (funExt⁻ q)
      where
      e : P.cofib i Cubical.Foundations.Equiv.≃ S₊ 4
      e = Under.sphere a
      u : P.cofib a → P.cofib i
      u = inc i
      w : u ∘ β ≡ (λ _ → P.inl tt)
      w = funExt λ x → sym (retEq e _) ∙ cong (invEq e) (Under.law a (β x) ∙ funExt⁻ p x) ∙ retEq e _

      q : inc v ∘ suspFun β ≡ (λ _ → P.inl tt)
      q = cong (_∘ suspFun β) (sym (snd (Split.under 1 i))) ∙ cong (fst (Split.under 1 i) ∘_)
        (sym (suspFunComp u β) ∙ cong suspFun w ∙ suspFunConst (P.inl tt))
        ∙ funExt (λ _ → sym (P.push north))

module On (e : Enhanced) where
  open Enhanced e
  open Bottom.On e using (i; lift-six)
  private
    w = inc a₃
  BottomCase = (β : S₊ 6 → P.cofib a₃) (z : S₊ 7 → S₊ 4) →
    suspFun w ∘ z ≡ suspFun β → i ∘ β ≡ a₆ →
    T.∥ Σ[ b ∈ Cubical.HITs.Susp.Susp^' 5 (P.cofib a₅) ]
      StemSeven.NineRunExcision.up 5 a₆ ≡ (λ _ → b) ∥₁

  abstract
    reduce : NonzeroCube → BottomCase → Result.On.Local e
    reduce nz k h = T.rec T.squash₁ (λ { (β , p) →
      T.rec T.squash₁ (λ { (j , q) →
        let same = suspFunComp (collapse {u = a₃}) β ∙ cong (_∘ suspFun β) (sym q)
              ∙ cong (j ∘_) (sym (suspFunComp i β) ∙ cong suspFun p)
            eq = cong (_∘ fst η₇) same ∙ cong (j ∘_) h
        in T.rec T.squash₁ (λ r → T.rec T.squash₁
          (λ { (z , v) → k β z v p }) (Pair.bottom a₃ β r))
          (zero nz (collapse ∘ β) (j north) eq) }) (NineRunCoordinate.On.coordinate e) }) (lift-six a₆)
