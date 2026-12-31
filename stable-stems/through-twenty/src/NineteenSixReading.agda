{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenSixReading where

-- With either compatible James choice, the Hopf invariant of a
-- Whitehead composite vanishes precisely on the involutions.
-- On the other hand σ² itself lifts through the Hopf invariant.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import SixHopfParity using (I₁₁; id₁₁; module L; module At)
open import StemSeven.Cyclic120 using (module Chart)
open import UnstableClient using (nine-five)
open import NineteenSixExact using (A₆; Y; H; c₆; finite)
open import NineteenSquareLine using (first; identifies)
open import FourteenthDescent using (ten)
open import FourteenTwelfthSplit using (E₁₀)
open import FourteenOctonionKernel using (σ²₉)
open import TenBinaryChart using (σ²₁₁)
open import EighteenFifthSquare using (kills)
open import KernelLabels using (Reach)
open import SixthTrace using (module W)
open import ThreeByThree using (Period)
import NineteenSixExact as X
import EighteenFifthExact
import EighteenFifthBound
import SixteenSixDouble as D
import StemSeven.EtaPre as Pre
import LoopConnecting
import BinaryReach
import SixJames
open IsGroupHom
open S using (∣_∣₂)

attach = π'∘∙Hom 24 W.w
module On (h : SixJames.James) (p : SixJames.Agreement h) where
  private
    module J = EighteenFifthExact.On h p using (module D; upper)
    module B = EighteenFifthBound.At h p using (module D; module X)
    module C = LoopConnecting.On h (isConnectedSubtr 3 3 J.D.first) 22 using (exact; i; δ)
    module Par = At h p using (module Low; module Test; detects)
    module A = L.Source 23 using (adj; up)
    module Z = L.Target 23 using (adj; down; up)
    Test : fst Y → Type₀
    Test y = isInKer (H h) (fst attach y) → Period 2 Y y
    Even : fst Y → Type₀
    Even y = Period 2 Y y → isInKer (H h) (fst attach y)

    abstract
      edge : isInKer C.δ (fst Z.down σ²₁₁)
      edge = sym (secEq (fst B.X.include , J.upper) _)
        ∙ cong (fst B.X.include) (B.D.vanishes σ²₉ kills) ∙ pres1 (snd B.X.include)

      hit : isInIm (H h) σ²₁₁
      hit = T.map (λ { (v , t) → fst A.up v , cong (fst Z.up)
        (cong (fst C.i) (Iso.ret (fst A.adj) v) ∙ t) ∙ Iso.sec (fst Z.adj) σ²₁₁ })
        (C.exact _ edge)

      even-susp : (x : π' 24 (S₊∙ 10)) → Even (fst E₁₀ x)
      even-susp = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → S.squash₂ _ _))
        λ v t → let f = Pre.With.At.by v (S₊∙ 11)
        in L.Right.natural 23 9 v h W.square
          ∙ Par.Test.transfer Par.detects (Chart.period 1 _ nine-five _) f
            (cong (pos 2 ℤ[ Y ]·_) (cong ∣_∣₂ (∘∙-idˡ (suspMap 23 v))) ∙ t) _
            (Par.Low.following W.square)

    module With (w : S₊∙ 11 →∙ S₊∙ 6) (q : fst (L.H h 9) ∣ w ∣₂ ≡ pos 2 ℤ[ I₁₁ ]· id₁₁) where
      abstract
        suspended : (x : π' 24 (S₊∙ 10)) → Test (fst E₁₀ x)
        suspended = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → S.squash₂ _ _))
          λ v t → let f = Pre.With.At.by v (S₊∙ 6)
                      g = Pre.With.At.by v (S₊∙ 11)
          in T.rec (S.squash₂ _ _) (λ { (n , r) → sym
            (L.Right.natural 23 9 v h ∣ w ∣₂ ∙ cong (fst g) q ∙ homPresℤ· g id₁₁ (pos 2)
              ∙ cong (pos 2 ℤ[ Y ]·_) (cong ∣_∣₂ (∘∙-idˡ (suspMap 23 v))))
            ∙ cong (fst (H h)) (cong (fst f) (sym r) ∙ homPresℤ· f W.square n)
            ∙ homPresℤ· (H h) (fst attach (fst E₁₀ ∣ v ∣₂)) n
            ∙ cong (n ℤ[ Y ]·_) t ∙ rUnitℤ· Y n })
            (W.kernel→multiple ∣ w ∣₂ (D.Section.zero w))

  abstract
    lift : Reach (H h) first
    lift = BinaryReach.lift c₆ (H h) 4 first (X.sixteen first)
      (subst (isInIm (H h)) identifies hit) finite

    even : (y : fst Y) → Even y
    even y = T.rec (isPropΠ λ _ → S.squash₂ _ _)
      (λ { (v , t) → subst Even t (even-susp v) }) (ten y)

    detects : (y : fst Y) → Test y
    detects y = T.rec2 (isPropΠ λ _ → S.squash₂ _ _)
      (λ { (w , q) (v , t) → subst Test t (With.suspended w q v) }) (D.On.exists h p) (ten y)
