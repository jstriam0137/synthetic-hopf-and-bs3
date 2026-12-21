{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthFibreGap where

-- The second comparison fibre has a gap two degrees past its first
-- nonzero group. The Moore correction is killed by four while the
-- mod-two comparison makes every class divisible by four.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (fiber; invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import CellObstruction using (Null; pointed)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.ScalarComposition using (source-degree)
open import HopfKernel.AttachmentKernel using (post-injective)
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
open import SyntheticGeometry.Cellular.EMRecognition using (connected-truncated-model)
open import SevenRestriction using (encode; u)
import JamesCupLift
import SixthFibre
import EleventhSixthKernel
import SixthMoore
import SixthGap
import TwelfthSixthColumn
open IsGroupHom
open ST using (∣_∣₂)

private
  module M = SixthMoore.At 1
  module Cup = JamesCupLift.At 4

  module Detect (X : Pointed₀) (c : isConnected 17 (typ X))
    (e : GroupEquiv (ℤGroup/ 3) (π'Gr 15 X)) (gap : isContr (π' 17 X))
    (w : S₊∙ 16 →∙ X) (mark : ∣ w ∣₂ ≡ fst (fst e) (1 , tt))
    (q : w ∘∙ M.d ≡ const∙ _ X)
    (quiet : (A : AbGroup ℓ-zero) → (f : typ X → EM A 18) → Null f) where
    open M.Over X c e gap w mark q using (module C; module B; seventeen; include)
    Y = Tr.hLevelTrunc∙ 20 C.Y
    t : C.Y →∙ Y
    t = Tr.∣_∣ₕ , refl
    cy : isConnected 19 (typ Y)
    cy = isOfHLevelRespectEquiv 0 (isoToEquiv (Tr.truncOfTruncIso 19 1)) seventeen
    model = connected-truncated-model 16 Y cy (Tr.isOfHLevelTrunc 20)
    p = fst (snd model)
    post = π'∘∙Hom 17 include
    H = π'Gr 17 X
    abstract
      vanishing : Null (fst (t ∘∙ C.j))
      vanishing = T.map (λ { (z , l) → fst p z , funExt λ a →
        sym (secEq p _) ∙ cong (fst p) (funExt⁻ l a) })
        (quiet (fst model) (invEq p ∘ fst (t ∘∙ C.j)))

      kernel : (x : fst H) → isInKer (π'∘∙Hom 17 C.j) x
      kernel = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
        post-injective 17 t (truncation-unit-connected 20) _ (pointed (t ∘∙ (C.j ∘∙ v))
          (T.map (λ { (z , l) → z , cong (_∘ fst v) l }) vanishing))

      bound : (x : fst H) → pos 4 ℤ[ H ]· x ≡ 1π' 18
      bound x = T.rec (ST.squash₂ _ _) (λ { (a , t) → cong (pos 4 ℤ[ H ]·_) (sym t)
        ∙ sym (homPresℤ· post a (pos 4)) ∙ cong (fst post) (M.bound a) ∙ pres1 (snd post) })
        (B.exact _ (kernel x))

  repr : {X : Pointed₀} (x : π' 16 X) →
    T.∥ Σ[ w ∈ (S₊∙ 16 →∙ X) ] ∣ w ∣₂ ≡ x ∥₁
  repr = ST.elim (λ _ → isProp→isSet T.squash₁) λ w → T.∣ w , refl ∣₁

module At (h : Cup.James) (p : Cup.Agreement encode u h) where
  open SixthFibre.On h p using (module D; module G; module F; connected; chart)
  private
    X = G.fib
    H = π'Gr 17 X
    cj : isConnectedFun 17 (fst D.j)
    cj y = Tr.rec isPropIsContr (λ q → subst (λ z → isConnected 17 (fiber (fst D.j) z)) q connected)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 5 D.first) (pt F.fib) y))
    quiet = SixthGap.Over.vanish (fst h) (pt F.fib) (fst D.j) cj (isConnectedSubtr 5 2 D.first)
    halves = TwelfthSixthColumn.At.halves h p
    abstract
      bound : (x : fst H) → pos 4 ℤ[ H ]· x ≡ 1π' 18
      bound x = T.rec (ST.squash₂ _ _) (λ e →
        T.rec (ST.squash₂ _ _) (λ { (w , mark) → T.rec (ST.squash₂ _ _)
          (λ q → Detect.bound X connected e (EleventhSixthKernel.On.fibre h p) w mark q quiet x)
          (Iso.fun ST.PathIdTrunc₀Iso (source-degree 15 3 w ∙ Chart.period 2 _ e ∣ w ∣₂)) })
        (repr (fst (fst e) (1 , tt)))) chart

  abstract
    fibre : isContr (π' 18 X)
    fibre = 1π' 18 , λ x → T.rec (ST.squash₂ _ _) (λ { (y , m) →
      T.rec (ST.squash₂ _ _) (λ { (z , n) → sym (bound z) ∙ multiply H z 2 2
        ∙ cong (pos 2 ℤ[ H ]·_) n ∙ m }) (halves y) }) (halves x)
