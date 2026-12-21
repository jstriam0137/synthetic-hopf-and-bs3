{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthFibreCover where

-- Cone off the Moore generator. The cofiber is 18-connected
-- and has vanishing restriction in cohomological degree 19.
-- Thus every class in π₁₉ comes from the bottom cell of the Moore space.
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
import SixthGapNext
import SixthFibreGap
import MooreSixteen
open import TripleCriterion using (higher)
open IsGroupHom
open ST using (∣_∣₂)

private
  module M = SixthMoore.At 1
  module Cup = JamesCupLift.At 4

  module Detect (X : Pointed₀) (c : isConnected 17 (typ X))
    (e : GroupEquiv (ℤGroup/ 3) (π'Gr 15 X)) (gap : isContr (π' 17 X))
    (w : S₊∙ 16 →∙ X) (mark : ∣ w ∣₂ ≡ fst (fst e) (1 , tt))
    (q : w ∘∙ M.d ≡ const∙ _ X)
    (quiet : (A : AbGroup ℓ-zero) → (f : typ X → EM A 19) → Null f) where
    open M.Over X c e gap w mark q public using (module C; seventeen; include)
    module R = C.In 16 (13 , refl)
    module B = C.In 18 (11 , refl)
    abstract
      eighteen : isContr (π' 18 X) → isConnected 20 (typ C.Y)
      eighteen gap' = higher C.Y 17 seventeen (1π' 18 , λ y →
        T.rec (ST.squash₂ _ _) (λ { (v , t) → sym (pres1 (snd (C.L.A→B 17)))
        ∙ cong (fst (C.L.A→B 17)) (isContr→isProp gap' _ v) ∙ t })
        (R.lifts (λ v _ → isContr→isProp MooreSixteen.seventeen v _) y))

    module Top (gap' : isContr (π' 18 X)) where
      Y = Tr.hLevelTrunc∙ 21 C.Y
      t : C.Y →∙ Y
      t = Tr.∣_∣ₕ , refl
      cy : isConnected 20 (typ Y)
      cy = isOfHLevelRespectEquiv 0 (isoToEquiv (Tr.truncOfTruncIso 20 1)) (eighteen gap')
      model = connected-truncated-model 17 Y cy (Tr.isOfHLevelTrunc 21)
      p = fst (snd model)
      post = π'∘∙Hom 18 include
      H = π'Gr 18 X
      abstract
        vanishing : Null (fst (t ∘∙ C.j))
        vanishing = T.map (λ { (z , l) → fst p z , funExt λ a →
          sym (secEq p _) ∙ cong (fst p) (funExt⁻ l a) })
          (quiet (fst model) (invEq p ∘ fst (t ∘∙ C.j)))

        kernel : (x : fst H) → isInKer (π'∘∙Hom 18 C.j) x
        kernel = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
          post-injective 18 t (truncation-unit-connected 21) _ (pointed (t ∘∙ (C.j ∘∙ v))
            (T.map (λ { (z , l) → z , cong (_∘ fst v) l }) vanishing))

        cover : (x : fst H) → isInIm (π'∘∙Hom 18 (include ∘∙ MooreSixteen.C.j)) x
        cover x = T.rec T.squash₁ (λ { (a , t) → T.map
          (λ { (u , l) → u , assoc u ∙ cong (fst post) l ∙ t }) (MooreSixteen.nineteen a) }) (B.exact _ (kernel x))
          where
          assoc : (u : π' 19 (S₊∙ 16)) → fst (π'∘∙Hom 18 (include ∘∙ MooreSixteen.C.j)) u ≡
            fst post (fst (MooreSixteen.C.L.A→B 18) u)
          assoc = ST.elim (λ _ → ST.isSetPathImplicit) λ v →
            cong ∣_∣₂ (∘∙-assoc include MooreSixteen.C.j v)

  repr : {X : Pointed₀} (x : π' 16 X) →
    T.∥ Σ[ w ∈ (S₊∙ 16 →∙ X) ] ∣ w ∣₂ ≡ x ∥₁
  repr = ST.elim (λ _ → isProp→isSet T.squash₁) λ w → T.∣ w , refl ∣₁

module At (h : Cup.James) (p : Cup.Agreement encode u h) where
  open SixthFibre.On h p using (module D; module G; module F; connected; chart)
  X = G.fib
  H = π'Gr 18 X
  private
    cj : isConnectedFun 17 (fst D.j)
    cj y = Tr.rec isPropIsContr (λ q → subst (λ z → isConnected 17 (fiber (fst D.j) z)) q connected)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 5 D.first) (pt F.fib) y))
    quiet = SixthGapNext.Over.vanish (fst h) (pt F.fib) (fst D.j) cj (isConnectedSubtr 6 1 D.first)
    module L = Chart 2 (π'Gr 15 X)

  abstract
    three : (v : π' 16 X) → pos 3 ℤ[ π'Gr 15 X ]· v ≡ 1π' 16
    three v = T.rec (ST.squash₂ _ _) (λ e → L.period e v) chart

    cover : (x : fst H) → T.∥ Σ[ v ∈ (S₊∙ 16 →∙ X) ]
      isInIm (π'∘∙Hom 18 v) x ∥₁
    cover x = T.rec T.squash₁ (λ e →
      T.rec T.squash₁ (λ { (w , mark) → T.map (λ q →
        let module U = Detect X connected e (EleventhSixthKernel.On.fibre h p) w mark q quiet in
        (U.include ∘∙ MooreSixteen.C.j) , U.Top.cover (SixthFibreGap.At.fibre h p) x)
        (Iso.fun ST.PathIdTrunc₀Iso (source-degree 15 3 w ∙ three ∣ w ∣₂)) })
      (repr (fst (fst e) (1 , tt)))) chart
