{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthThirdKernel where

-- The next group of the cofiber is a quotient of the first stable
-- stem. Thus a double removes the fourth-stage contribution.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import CellObstruction using (Null; pointed)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.ClassicalLow using (first)
open import HopfKernel.AttachmentKernel using (post-injective; post-surjective)
open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
open import SyntheticGeometry.Cellular.EMRecognition using (connected-truncated-model)
open import TripleCriterion using (higher)
open import Cubical.Homotopy.Loopspace using (Ω)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import ConeEdge
import FourthColumn
open IsGroupHom
open ST using (∣_∣₂)

module For (A : Pointed₀) (f : A →∙ Ω (S₊∙ 5)) (c : isConnectedFun 16 (fst f))
    (dim-three : Dim.Dimension ℓ-zero 12 (typ A)) where
  module Q = FourthColumn.Quotient (fst f) c dim-three
  X = Q.X
  H = π'Gr 16 X

  module Attach (w : S₊∙ 16 →∙ X) (onto : isSurjective (π'∘∙Hom 15 w)) where
    cw : isConnectedFun 16 (fst w)
    cw = isConnectedFunCancel' (fst w) (λ _ → tt) 16
      (isConnected→isConnectedFun _ Q.connected)
      (isConnected→isConnectedFun _ (isConnectedSubtr 16 1 (sphereConnected 16)))

    module C = ConeEdge.At 16 15 w (sphereConnected 16) cw
    module A = C.In 16 (13 , refl)
    abstract
      dies : (v : π' 16 X) → isInKer (C.L.A→B 15) v
      dies v = T.rec (ST.squash₂ _ _) (λ { (u , e) →
        cong (fst (C.L.A→B 15)) (sym e) ∙ null u }) (onto v)
        where
        null : (u : π' 16 (S₊∙ 16)) → isInKer (C.L.A→B 15) (fst (π'∘∙Hom 15 w) u)
        null = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
          pointed (C.j ∘∙ (w ∘∙ f)) T.∣ P.inl tt , funExt (λ z → sym (P.push (fst f z))) ∣₁

      connected : isConnected 18 (typ C.Y)
      connected = higher C.Y 15 (isConnectedCofib 15 {f = fst w} cw)
        (1π' 16 , λ y → T.rec (ST.squash₂ _ _) (λ { (v , t) → sym (dies v) ∙ t })
          (post-surjective 15 C.j (inrConnected 17 (λ _ → tt) (fst w)
            (isConnected→isConnectedFun _ (sphereConnected 16))) y))

    Y = Tr.hLevelTrunc∙ 19 C.Y
    t : C.Y →∙ Y
    t = Tr.∣_∣ₕ , refl
    cy : isConnected 18 (typ Y)
    cy = isOfHLevelRespectEquiv 0 (isoToEquiv (Tr.truncOfTruncIso 18 1)) connected
    model = connected-truncated-model 15 Y cy (Tr.isOfHLevelTrunc 19)
    p = fst (snd model)
    post = π'∘∙Hom 16 w

    abstract
      vanishing : Null (fst (t ∘∙ C.j))
      vanishing = T.map (λ { (z , l) → fst p z , funExt λ a →
        sym (secEq p _) ∙ cong (fst p) (funExt⁻ l a) })
        (Q.gap (fst model) (invEq p ∘ fst (t ∘∙ C.j)))

      kernel : (x : fst H) → isInKer (π'∘∙Hom 16 C.j) x
      kernel = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
        post-injective 16 t (truncation-unit-connected 19) _ (pointed (t ∘∙ (C.j ∘∙ v))
          (T.map (λ { (z , l) → z , cong (_∘ fst v) l }) vanishing))

      bound : (x : fst H) → pos 2 ℤ[ H ]· x ≡ 1π' 17
      bound x = T.rec (ST.squash₂ _ _) (λ { (a , t) → cong (pos 2 ℤ[ H ]·_) (sym t)
        ∙ sym (homPresℤ· post a (pos 2)) ∙ cong (fst post) (Chart.period 1 _ (first 13) a)
        ∙ pres1 (snd post) }) (A.exact _ (kernel x))

  abstract
    connected : isConnected 5 (typ A)
    connected = connectedFunPresConnected 5
      (isConnectedPath 5 (sphereConnected 5) _ _)
      (isConnectedFunSubtr 5 11 _ c)

    high : (x : fst H) → pos 2 ℤ[ H ]· x ≡ 1π' 17
    high x = T.rec (ST.squash₂ _ _) (λ { (w , a) → Attach.bound w a x }) Q.cyclic

  module Edge = ConeEdge.At 4 15 f connected c
  module Bound = Edge.In 15 (2 , refl)

  abstract
    two : (x : π' 16 A) → isInKer (π'∘∙Hom 15 f) x → pos 2 ℤ[ π'Gr 15 A ]· x ≡ 1π' 16
    two = Bound.reflect (1 , refl) 2 high

open import TwelfthFiniteJames using (dim-three; third)
import StemSeven.JamesFinite as F

abstract
  two : (x : π' 16 F.three) → isInKer third x → pos 2 ℤ[ π'Gr 15 F.three ]· x ≡ 1π' 16
  two = For.two F.three F.read-three F.read-three-connected dim-three
