{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenAttaching where

-- A single nullhomotopy on the second James stage supplies the cubic
-- root. No chosen orientation of the top James disk is required.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; suspFun)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.Data.Empty as Empty
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Relation.Nullary using (¬_)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.JamesMixedBoundary using (Cone; collapse)
open import StemSeven.JamesBoundary using (third-attaching)
open import SevenFibreHopf using (module Adj)
open import ThreeByThree using (Period)
open import ElevenCubic using (A; D; H; target; indivisible)
open import ElevenThreePrimary using (Root; module OnFive)
open import CubicJamesMap using (X; Z; cubic; realize; η; Reading; top)
import StemSeven.EtaPre as Pre
import StemSeven.JamesReading as J
import StemSeven.JamesFiniteNull as N
import BetaOne as B
import MixedJames
import ThirdAction
import ThirdCellTest
import StableStems.Third
import ElevenChart as C
import ElevenLowExponent
import ElevenCanonicalTwo
import CubicGenerator as G
open ST using (∣_∣₂)

-- The order-nine test only requires that the cubic value generates
-- a subgroup containing α₁. The integer witness may be truncated.
Spans : fst A → Type₀
Spans x = T.∥ Σ[ k ∈ ℤ ] k ℤ[ D ]· fst H x ≡ target ∥₁

module FromCubic (x : fst A) (spans : Spans x) where
  private
    module M = GroupStr (snd D)
    s = Torsion.scale A (π'-comm 14 {A = S₊∙ 5})
    z = fst (s 112) x

    abstract
      nine : Period 9 A z
      nine = sym (multiply A x 9 112) ∙ multiply A x 2 504
        ∙ cong (pos 2 ℤ[ A ]·_) (ElevenLowExponent.five x) ∙ rUnitℤ· A (pos 2)

      contains : (k : ℤ) → k ℤ[ D ]· fst H x ≡ target → fst H (k ℤ[ A ]· z) ≡ target
      contains k e = cong (fst H) (sym (homPresℤ· (s 112) x k))
        ∙ homPresℤ· H (k ℤ[ A ]· x) (pos 112)
        ∙ cong (pos 112 ℤ[ D ]·_) (homPresℤ· H x k ∙ e)
        ∙ sym (M.·IdR _) ∙ snd (inverse 3 112 1 37 refl) D target (B.three 8)

      exact : ¬ Period 3 A z
      exact t = T.rec2 Empty.isProp⊥ (λ { chart (k , e) →
        let u = k ℤ[ A ]· z
            d = Chart.divide 8 C.Small.group chart 2 3 refl (u , period k nine)
              (kerGroup≡ C.Small.scale (period k t))
        in indivisible (u , contains k e) (fst (fst d)) (cong fst (snd d)) })
        OnFive.C.chart spans
        where
        period : (k : ℤ) {n : Cubical.Data.Nat.ℕ} → Period n A z → Period n A (k ℤ[ A ]· z)
        period k {n} p = homPresℤ· (s n) z k ∙ cong (k ℤ[ A ]·_) p ∙ rUnitℤ· A k

  order : C.Order A
  order = z , nine , exact

  root : Root
  root = G.from-triple (fst (fst y)) (cong fst (snd y))
    where
    e : GroupEquiv (ℤGroup/ 9) C.Small.group
    e = C.Mark.chart 1 order OnFive.C.small
    t : fst C.Small.group
    t = G.bottom , multiply A G.bottom 3 3 ∙ cong (pos 3 ℤ[ A ]·_) G.killed ∙ rUnitℤ· A (pos 3)
    y = Chart.divide 8 C.Small.group e 2 3 refl t (kerGroup≡ C.Small.scale G.killed)

α = B.α₁ 6
σ = Pre.With.straight α

-- A lift through the cone need only have the specified collapse.
-- There is no condition on how a multiple is pushed off the top cell.
Coextension = Σ[ y ∈ (S₊ 15 → Cone) ] (realize (y north) ≡ pt X) × (collapse ∘ y ≡ fst σ)

module FromCone (v : Coextension) where
  private
    module U = Adj (S₊∙ 4) 14
    module V = Adj (S₊∙ 12) 14
    y : S₊∙ 15 →∙ X
    y = realize ∘ fst v , fst (snd v)
    evaluate = π'∘∙Hom 14 cubic
    read = compGroupHom (Pre.With.At.by α Z) V.up

  x : fst A
  x = fst U.up ∣ y ∣₂

  private
    abstract
      one : fst read ∣ η ∣₂ ≡ target
      one = sym (cong ∣_∣₂ (bot□ {A = S₊∙ 12} 14
         (Cubical.Homotopy.Group.SuspensionMap.suspMap 13 α)))
        ∙ cong (fst (suspMapπ'Hom {A = S₊∙ 12} 14)) (B.step 6) ∙ B.step 7

    module At (t : Reading) where
      r = fst t
      a = fst (snd t)
      p = fst (snd (snd t))
      q = snd (snd (snd t))
      b : S₊∙ 12 →∙ Z
      b = r , funExt⁻ q north ∙ snd η
      g : S₊∙ 12 →∙ S₊∙ 12
      g = suspFun a , refl
      f = π'∘∙Hom 11 b

      abstract
        value : fst H x ≡ fst read ∣ b ∣₂
        value = cong (fst V.up) (cong (fst evaluate) (Iso.ret (fst U.adj) ∣ y ∣₂)
          ∙ cong ∣_∣₂ (→∙Homogeneous≡ {f∙ = cubic ∘∙ y}
            {g∙ = b ∘∙ Cubical.Homotopy.Group.SuspensionMap.suspMap 13 α} (isHomogeneousPath _ _)
            (cong (_∘ fst v) p ∙ cong (r ∘_) (snd (snd v))
              ∙ cong (λ z → r ∘ fst z) (Pre.With.to-normal α))))

        detects : (k : ℤ) → ∣ g ∣₂ ≡ k ℤ[ π'Gr 11 (S₊∙ 12) ]· ∣ idfun∙ _ ∣₂
          → k ℤ[ D ]· fst H x ≡ target
        detects k d = cong (k ℤ[ D ]·_) value ∙ sym (homPresℤ· read ∣ b ∣₂ k)
          ∙ cong (fst read) (sym degree) ∙ one
          where
          degree : ∣ η ∣₂ ≡ k ℤ[ π'Gr 11 Z ]· ∣ b ∣₂
          degree = cong ∣_∣₂ (→∙Homogeneous≡ {f∙ = η} {g∙ = b ∘∙ g} (isHomogeneousPath _ _) (sym q))
            ∙ cong (fst f) d ∙ homPresℤ· f ∣ idfun∙ _ ∣₂ k
            ∙ cong (k ℤ[ π'Gr 11 Z ]·_) (cong ∣_∣₂ (∘∙-idˡ b))

  spans : Spans x
  spans = T.map (λ t → let k , e = πₙ'Sⁿ-gen-by-idfun 11 ∣ At.g t ∣₂ in k , At.detects t k e) top

  open FromCubic x spans public

Null : Type₀
Null = (u : S₊ 14) → fst third-attaching (fst α u) ≡ pt J.stage

abstract
  inhabited : T.∥ Null ∥₁
  inhabited = T.map (λ p u i → fst (p i) u) (Iso.fun ST.PathIdTrunc₀Iso null)
    where
    null : ∣ third-attaching ∘∙ α ∣₂ ≡ 1π' 14
    null = cong (fst MixedJames.attach) (B.α₁-class 6)
      ∙ homPresℤ· MixedJames.attach ∣ StableStems.Third.generator 6 ∣₂ (pos 16)
      ∙ sym ThirdCellTest.twice ∙ cong (pos 2 ℤ[ MixedJames.A ]·_) ThirdAction.vanishing
      ∙ rUnitℤ· MixedJames.A (pos 2)

module With (h : Null) where
  private
    y : S₊ 15 → Cone
    y north = P.inr (pt J.stage)
    y south = P.inl tt
    y (merid u i) = (P.push (fst α u) ∙ cong P.inr (h u)) (~ i)

    based : realize (y north) ≡ pt X
    based = cong (λ f → fst f (pt J.stage)) N.read-agrees ∙ snd J.read-word

    abstract
      projection : collapse ∘ y ≡ fst σ
      projection = funExt eq
        where
        eq : (z : S₊ 15) → collapse (y z) ≡ fst σ z
        eq north = refl
        eq south = refl
        eq (merid x i) j = (cong-∙ collapse (P.push (fst α x)) (cong P.inr (h x))
          ∙ sym (rUnit (sym (merid (fst α x))))) j (~ i)

  open FromCone (y , based , projection) public using (x; spans; root; order)
  module Charts = ElevenCanonicalTwo.Integral root
