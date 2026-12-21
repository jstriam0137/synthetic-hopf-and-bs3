{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenFourthImage where

-- The suspension out of S⁴ has image exactly the subgroup killed by
-- 84. On the double suspension out of S³, stabilization is injective
-- and identifies the image with the order-84 stable subgroup.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (bot□)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupEquiv; GroupHom; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; GroupEquiv→GroupHom; BijectionIsoToGroupEquiv; compGroupEquiv; invGroupEquiv)
open import Cubical.Algebra.Group.Subgroup using (imGroup; kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import SevenFibreHopf using (module Adj)
open import ElevenIntegral using (G; H; Four)
open import EleventhDescent using (A)
open import PrimaryImage using (E²; E₆)
open import EtaTop using (E₃)
open import PrimaryEpsilon using (ε₆)
open import BinaryJamesFour using (E)
open import ElevenStability using (Stable; stabilize)
open import ThirdAxes using (up)
open import ElevenCanonicalTwo using (d)
open import ElevenTriples using (diagonal)
open import ElevenSixths using (module Quotient; stable; stable-mark; ω; projects)
open import ElevenFive using (kernel)
open import ElevenPrimary using (through)
open import KleinKernel using (Klein)
open import SuspensionComposition using (iterate)
import ElevenOrderEight
import ElevenUnstable
import ElevenLowChoices as L
import CubicGenerator as C
import ElevenCubic
import SevenPrimary
import FiveJames
import RimFifteen
import NineWhitehead
import EtaTop
open import ProductExponent using (cyclic; pair)
open IsGroupHom
open ST using (∣_∣₂)

private
  module X = GroupStr (snd G)
  module Y = GroupStr (snd H)
  module Z = GroupStr (snd A)
  module U = GroupStr (snd Stable)
  T₈₄ = Quotient.group
  module Axis = Chart 83 T₈₄ stable
  scale = Torsion.scale Stable (π'-comm 22 {A = S₊∙ 13})

  opaque
    all : (x : fst Four) → Period 84 Four x
    all = pair (pair (cyclic 1 42) (pair (cyclic 1 42) (cyclic 1 42)))
      (pair (pair (cyclic 3 21) (pair (cyclic 1 42) (cyclic 1 42)))
        (pair (cyclic 2 28) (cyclic 6 12)))

    period : (x : fst H) → Period 84 H x
    period x = T.rec (Y.is-set _ _) (λ e → let t = invEq (fst e) x in
      subst (Period 84 H) (secEq (fst e) x) (send {n = 84} (GroupEquiv→GroupHom e) t (all t)))
      ElevenUnstable.fifteen-four

    bottom : (x : fst H) → fst ElevenCubic.bottom (fst RimFifteen.enter x) ≡ fst E x
    bottom = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong (fst (Adj.up (S₊∙ 4) 14)) (cong ∣_∣₂ (sym (∘∙-assoc J.read-word b u)
        ∙ cong (_∘∙ u) (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt FiveJames.bottom-unit))))
      ∙ sym (cong ∣_∣₂ (bot□ {A = S₊∙ 4} 14 u))
      where
      import StemSeven.JamesReading as J
      open import RimInjection using (b)

    reach : isInIm up (fst stabilize ω)
    reach = T.map (λ { (l , _ , p) → combine l , computes l p ∙ sym (projects diagonal) }) L.exists
      where
      module D = SevenPrimary.Stable 0
      tail : fst G
      tail = C.generator X.· (pos 3 ℤ[ G ]· SevenPrimary.Three.element)
      combine : fst G → fst G
      combine l = pos 3 ℤ[ G ]· l X.· (pos 2 ℤ[ G ]· tail)
      marks : fst up tail ≡ fst stabilize (fst through C.generator) U.·
        (pos 3 ℤ[ Stable ]· D.element)
      marks = pres· (snd up) _ _
        ∙ cong₂ U._·_ (cong (fst stabilize) (sym (bottom (fst E₃ C.generator))))
          (homPresℤ· up SevenPrimary.Three.element (pos 3))

      computes : (l : fst G) → fst up l ≡ pos 2 ℤ[ Stable ]· d →
        fst up (combine l) ≡ pos 2 ℤ[ Stable ]· diagonal
      computes l p = pres· (snd up) _ _
        ∙ cong₂ U._·_ (homPresℤ· up l (pos 3) ∙ cong (pos 3 ℤ[ Stable ]·_) p
          ∙ sym (multiply Stable d 3 2) ∙ multiply Stable d 2 3)
          (homPresℤ· up tail (pos 2) ∙ cong (pos 2 ℤ[ Stable ]·_) marks)
        ∙ sym (pres· (snd (scale 2)) _ _)

    project : (y : fst T₈₄) → isInIm up (fst y)
    project y = T.map (λ { (v , t) → pos n ℤ[ G ]· v , homPresℤ· up v (pos n)
      ∙ cong (pos n ℤ[ Stable ]·_) (t ∙ sym stable-mark)
      ∙ sym (homPresℤ· forget Axis.generator (pos n)) ∙ cong fst (Axis.generates y) }) reach
      where
      n : ℕ
      n = fst (invEq (fst stable) y)
      forget : GroupHom T₈₄ Stable
      forget = fst , makeIsGroupHom λ _ _ → refl

  read : GroupHom (imGroup E²) T₈₄
  fst read (x , q) = fst stabilize x , send {n = 84} stabilize x
    (T.rec (Z.is-set _ _) (λ { (v , e) → subst (Period 84 A) e
      (send {n = 84} E (fst E₃ v) (period _)) }) q)
  snd read = makeIsGroupHom λ x y → kerGroup≡ Quotient.scale (pres· (snd stabilize) (fst x) (fst y))

  opaque
    injective : (x : fst (imGroup E²)) → isInKer read x → x ≡ GroupStr.1g (snd (imGroup E²))
    injective (x , q) p = Σ≡Prop (λ _ → T.squash₁)
      (T.rec (Z.is-set _ _) (λ { (v , e) → sym e
        ∙ ElevenOrderEight.reflect v (cong (fst stabilize) e ∙ cong fst p) }) q)

    surjective : (y : fst T₈₄) → isInIm read y
    surjective y = T.map (λ { (v , e) → (fst E² v , T.∣ v , refl ∣₁) , kerGroup≡ Quotient.scale e }) (project y)

stable-image : GroupEquiv (imGroup E²) T₈₄
stable-image = BijectionIsoToGroupEquiv (bijIso read injective surjective)

double-chart : GroupEquiv (ℤGroup/ 84) (imGroup E²)
double-chart = compGroupEquiv stable (invGroupEquiv stable-image)

private
  left = fst EtaTop.post NineWhitehead.bottom
  right = fst EtaTop.post (fst (iterate 13 5 1) ε₆)

  translate : fst Klein → fst H
  translate (i , j) = (pos (fst i) ℤ[ H ]· left) Y.· (pos (fst j) ℤ[ H ]· right)

  opaque
    suspended : (k : fst Klein) → fst E (translate k) ≡ fst (fst (fst kernel) k)
    suspended (i , j) = pres· (snd E) _ _ ∙ cong₂ Z._·_
      (homPresℤ· E left (pos (fst i))) (homPresℤ· E right (pos (fst j)))

    residual : (x : fst A) → isInKer stabilize x → Σ[ v ∈ fst H ] fst E v ≡ x
    residual x p = translate k , suspended k ∙ cong fst (secEq (fst kernel) (x , p))
      where
      k : fst Klein
      k = invEq (fst kernel) (x , p)

opaque
  descends : (x : fst A) → Period 84 A x → isInIm E x
  descends x p = T.map adjust (project (fst stabilize x , send {n = 84} stabilize x p))
    where
    adjust : (Σ[ v ∈ fst G ] fst up v ≡ fst stabilize x) → Σ[ y ∈ fst H ] fst E y ≡ x
    adjust (v , t) =
      let u = fst E² v
          w = Z.inv u Z.· x
          z = residual w (pres· (snd stabilize) _ _ ∙ cong (U._· fst stabilize x)
             (presinv (snd stabilize) u ∙ cong U.inv t) ∙ U.·InvL _)
      in fst E₃ v Y.· fst z , pres· (snd E) _ _ ∙ cong (u Z.·_) (snd z)
         ∙ Z.·Assoc _ _ _ ∙ cong (Z._· x) (Z.·InvR u) ∙ Z.·IdL _

  exact : (x : fst A) → isInIm E x ≡ Period 84 A x
  exact x = hPropExt T.squash₁ (Z.is-set _ _)
    (T.rec (Z.is-set _ _) (λ { (v , t) → subst (Period 84 A) t (send {n = 84} E v (period v)) }))
    (descends x)
