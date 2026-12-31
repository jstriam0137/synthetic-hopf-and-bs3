{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeLowerMeasurements where

-- Three lower tracks with common base k. Each comparison gives
-- three cohomology classes on W, independent of base point paths.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import SuspendedProjectiveClass using (K)

private module EMTrackMeasurement where
  -- Measuring a nullhomotopy against a reference commutes with
  -- base change and with a change of the comparison paths.
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; _+ₕ∙_)
  open import AdamsTerms using (H; module At)
  open IsGroupHom

  open import Cubical.Foundations.GroupoidLaws using (assoc; cong-∙)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
  import EMTrackClass
  import ProbeCupDifference

  module Over (k : ℕ) {F : Type} (f : F → typ (K (2 + k))) where
    module D = EMTrackClass.At ℤ/2 k using (module On; B; class; n; natural; δ)
    open D using (n; B)
    open ProbeCupDifference.At-degree k using (module M; reads)
    Null : F → Type
    Null x = f x ≡ 0ₖ (suc n)

    module Test {U W : Pointed₀} (j : W →∙ U) (x : typ U → F)
      (y : typ W → F) (z : (w : typ W) → Null (y w)) where
      module A = D.On W using (after; before; difference; sum)
      module C = D.On U using (difference)
      Path-to = (w : typ W) → x (fst j w) ≡ y w
      Input = (u : typ U) → Null (x u)
      Travel = (w : typ W) → x (fst j w) ≡ x (fst j w)
      via : Path-to → (w : typ W) → Null (x (fst j w))
      via p w = cong f (p w) ∙ z w
      along : Travel → Input → (w : typ W) → Null (x (fst j w))
      along r b w = cong f (r w) ∙ b (fst j w)
      value : Path-to → Input → fst (H W n)
      value p a = A.difference (via p) (λ w → a (fst j w))

      abstract
        point : (p : Path-to) (a : Input) →
          D.class W (λ w → M.loop n (via p w) (a (fst j w))) ≡ value p a
        point p a = cong (D.class W) (funExt λ w → reads (via p w) (a (fst j w)))

        adjust : (p : Path-to) (a b : Input) →
          value p b ≡ value p a +ₕ∙ coHomFun∙ n j (C.difference a b)
        adjust p a b = A.sum (via p) (λ w → a (fst j w)) (λ w → b (fst j w))
          ∙ cong (value p a +ₕ∙_) (D.natural j (λ u → D.δ (a u) (b u)))

        move : (p q : Path-to) (a b : Input) (r : Travel) →
          ((w : typ W) → r w ∙ q w ≡ p w) →
          value q b ≡ value p a +ₕ∙ A.difference (λ w → a (fst j w)) (along r b)
        move p q a b r e = sym (A.before (λ w → cong f (r w)) (via q) (λ w → b (fst j w)))
          ∙ cong (λ h → A.difference h (along r b)) (funExt λ w →
            assoc (cong f (r w)) (cong f (q w)) (z w)
            ∙ cong (_∙ z w) (sym (cong-∙ f (r w) (q w)) ∙ cong (cong f) (e w)))
          ∙ A.sum (via p) (λ w → a (fst j w)) (along r b)

      module Compare (p q : Path-to) (a b : Input) (m : (u : typ U) → x u ≡ x u) where
        moved : Input
        moved u = cong f (m u) ∙ b u
        δ = C.difference a moved
        abstract
          restrict : {V : Pointed₀} (i : V →∙ W) →
            ((v : typ V) → m (fst j (fst i v)) ∙ q (fst i v) ≡ p (fst i v)) →
            coHomFun∙ n i (value q b) ≡ coHomFun∙ n i (value p a) +ₕ∙ coHomFun∙ n i (coHomFun∙ n j δ)
          restrict {V} i e = sym (D.natural i (λ w → D.δ (via q w) (b (fst j w))))
            ∙ sym (L.before (λ v → cong f (m (fst j (fst i v)))) (λ v → via q (fst i v))
              (λ v → b (fst j (fst i v))))
            ∙ cong (λ h → L.difference h (λ v → moved (fst j (fst i v)))) (funExt λ v →
              let w = fst i v in assoc (cong f (m (fst j w))) (cong f (q w)) (z w)
              ∙ cong (_∙ z w) (sym (cong-∙ f (m (fst j w)) (q w)) ∙ cong (cong f) (e v)))
            ∙ D.natural i (λ w → D.δ (via p w) (moved (fst j w)))
            ∙ cong (coHomFun∙ n i) (adjust p a moved) ∙ pres· (snd (coHomHom∙ n i)) (value p a) (coHomFun∙ n j δ)
            where module L = D.On V

          full : (r : Travel) → ((w : typ W) → r w ∙ q w ≡ p w) →
            value q b ≡ value p a +ₕ∙ (coHomFun∙ n j δ +ₕ∙
              A.difference (λ w → cong f (m (fst j w))) (λ w → cong f (r w)))
          full r e = move p q a b r e ∙ cong (value p a +ₕ∙_)
            (A.sum (λ w → a (fst j w)) (λ w → moved (fst j w)) (along r b)
            ∙ cong₂ _+ₕ∙_ (D.natural j (λ u → D.δ (a u) (moved u)))
              (A.after (λ w → cong f (m (fst j w))) (λ w → cong f (r w)) (λ w → b (fst j w))))

private module ProbeFourthNull where
  -- The value of the fourth track is constrained only modulo the
  -- pullback of classes with zero free v coefficient.

  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙; _+ₕ∙_)
  open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
  open import AdamsTerms using (H; module At)

  private module ProbeFrontReference where
    -- The free comparison yields one well-defined binary coefficient
    -- even when the frame is moved at the same time.
    open IsGroupHom

    open import ProbeFrontCore using (L)
    import LoopFamilyReadout as F
    open import PointwiseAdem using (E; add)
    open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-zero)
    open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (lUnitₖ)
    open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
    open import TowerProbe using (G; v; x)
    open import TowerProbeIntegral using (module I)
    open import ChosenProbe using (c)
    open import ProbeFrontSubstitution using (Move₀; frame; turn; front; bridge; movement; module D; module C)
    open import ProbeFrontIdentity using (word; part)
    import ProbeFrontIntegral as R
    import ProbeProjectiveCoordinates as Dual
    import EMTrackSubspace

    Clear : fst (H G 54) → Type
    Clear a = fst Dual.s a ≡ false
    abstract
      plus : (a b : fst (H G 54)) → Clear a → Clear b → Clear (a +ₕ∙ b)
      plus a b p q = pres· (snd Dual.s) a b ∙ cong₂ (AbGroupStr._+_ (snd Scalars)) p q
    module N = EMTrackSubspace.Over.Bound 53 G Clear plus using (Related; left; right; across; back; trans)

    private
      abstract
        drop : (g : typ G) → word (frame g) ≡ part (fst x g) (Sq⁺ 51 1 (fst v g))
        drop g = cong (λ z → add 55 z (part (fst x g) (Sq⁺ 51 1 (fst v g)))) (Sq⁺-zero 53 2)
          ∙ lUnitₖ {G = ℤ/2} 55 _

        exchange : {X Y : Type} (f g : X → Y) (e : (x : X) → f x ≡ g x)
          {u v : X} (p : u ≡ v) → cong f p ∙ e v ≡ e u ∙ cong g p
        exchange f g e {u} = J (λ v p → cong f p ∙ e v ≡ e u ∙ cong g p)
          (sym (lUnit (e u)) ∙ rUnit (e u))

    abstract
      shift-word : (f : typ L → E 55) (a : (l : typ L) → f l ≡ word l)
        (l : typ L) (p : l ≡ l) →
        D.δ refl (cong f p) ≡ D.δ refl (cong word p)
      shift-word f a l p = sym (D.suffix refl (cong f p) (a l))
        ∙ cong₂ D.δ (sym (lUnit (a l)) ∙ rUnit (a l)) (exchange f word a p)
        ∙ D.prefix (a l) refl (cong word p)

    module On (f : typ L → E 55) where
      Data = ((l : typ L) → f l ≡ word l) × R.Bridge
      top : typ G → E 55
      top g = fst I.s (fst c g)
      Reference = C.Track (λ g → f (frame g)) top
      ref : Data → Reference
      ref (a , h) g = a (frame g) ∙ (drop g ∙ R.specialize h g)
      change : Move₀ → Reference → Reference
      change m j g = cong f (turn m g) ∙ j g
      abstract
        inert : (p q : Data) → N.Related (ref p) (ref q)
        inert (a , h) (b , k) = N.across (λ g → a (frame g)) (λ g → b (frame g))
          (λ g → drop g ∙ R.specialize h g) (λ g → drop g ∙ R.specialize k g)
          (front (λ l → D.δ (a l) (b l)))
          (N.left drop (R.specialize h) (R.specialize k) (bridge (λ z → D.δ (h z) (k z))))

        motion : (p : Data) (m : Move₀) → N.Related (ref p) (change m (ref p))
        motion p m = cong (fst Dual.s) (cong (D.class G) (funExt λ g →
          cong (λ z → D.δ z (change m (ref p) g)) (lUnit (ref p g))
          ∙ D.suffix refl (cong f (turn m g)) (ref p g)
          ∙ shift-word f (fst p) (frame g) (turn m g))) ∙ movement m

        agree : (p q : Data) (m : Move₀) → N.Related (change m (ref q)) (ref p)
        agree p q m = N.back (ref p) (change m (ref q))
          (N.trans (ref p) (ref q) (change m (ref q)) (inert p q) (motion q m))

  open IsGroupHom

  open import ProbeFrontCore using (L)
  import LoopFamilyReadout as F
  open import PointwiseAdem using (E; add)
  open import Cubical.Data.Sigma using (Σ-syntax)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
  open import Cubical.Foundations.GroupoidLaws using (assoc)
  open import TowerProbe using (G)
  open import TowerProbeIntegral using (module I)
  open import ChosenProbe using (c)
  open import ProbeFrontSubstitution using (Move₀; frame; turn; module D; module C)
  import ProbeFrontIdentity
  import ProbeFrontIntegral as R
  import ProbeProjectiveCoordinates as Dual
  import EMTrackSubspace
  open ProbeFrontReference using (Clear; plus; module On)
  import EMTrackClass

  module Over {U : Pointed₀} (j : U →∙ G) where
    module A = EMTrackClass.At.On ℤ/2 53 U using (Track; difference; sum; zero; before; after)
    Allowed : fst (H U 54) → Type
    Allowed a = Σ[ d ∈ fst (H G 54) ] Clear d × (coHomFun∙ 54 j d ≡ a)
    abstract
      initial : Allowed (0ₕ∙ 54)
      initial = 0ₕ∙ 54 , pres1 (snd Dual.s) , pres1 (snd (coHomHom∙ 54 j))
      add₄ : (x y : fst (H U 54)) → Allowed x → Allowed y → Allowed (x +ₕ∙ y)
      add₄ x y (a , p , e) (b , q , t) = a +ₕ∙ b , plus a b p q ,
        pres· (snd (coHomHom∙ 54 j)) a b ∙ cong₂ _+ₕ∙_ e t
    module B = EMTrackSubspace.Over.Bound 53 U Allowed add₄ using (Related; trans; compare; back)

    module For (f : typ L → E 55) (zero₅ : (u : typ U) → fst I.s (fst c (fst j u)) ≡ 0ₖ 55) where
      module N = On f using (Data; Reference; ref; change; agree)
      open N public using (Data)
      Null = (u : typ U) → f (frame (fst j u)) ≡ 0ₖ 55
      path : Data → Null
      path d u = N.ref d (fst j u) ∙ zero₅ u
      Admissible : Null → Type
      Admissible p = Σ[ d ∈ Data ] B.Related p (path d)
      along : Move₀ → Null → Null
      along m p u = cong f (turn m (fst j u)) ∙ p u
      private
        abstract
          same : (d e : Data) (m : Move₀) → B.Related (along m (path e)) (path d)
          same d e m = C.difference a b , N.agree d e m ,
            sym (EMTrackClass.At.natural ℤ/2 53 j (λ g → D.δ (a g) (b g)))
            ∙ sym (A.after (λ u → a (fst j u)) (λ u → b (fst j u)) zero₅)
            ∙ cong (λ z → A.difference z (path d)) (funExt λ u →
              sym (assoc (cong f (turn m (fst j u))) (N.ref e (fst j u)) (zero₅ u)))
            where
            a b : N.Reference
            a = N.change m (N.ref e)
            b = N.ref d

      abstract
        begin : (d : Data) → Admissible (path d)
        begin d = d , subst Allowed (sym (A.zero (path d))) initial

        adjust : (p q : Null) → Admissible p → B.Related p q → Admissible q
        adjust p q (d , a) h = d , B.trans q p (path d) (B.back p q h) a

        compare : (m : Move₀) (p q : Null) → Admissible p → Admissible q → B.Related p (along m q)
        compare m p q (d , a) (e , b) = B.compare p (path d) q (path e)
          (λ u → cong f (turn m (fst j u))) (same d e m) a b

open import Cubical.Data.Sigma using (_×_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import StableTower using (T₁₂)
import StableTimeline
open import ChosenProbe using (c)
open import ProbeWideMark using (W; to-U)
open import PointwiseProbeNull using (module P)
open P using (U⁺; project)
open import ProbeFrontCore using (L)
open import ProbeMatchRule using (Move)
open import ProbeProjectiveRestriction using (restrict)
import ProbeFrontPath
import ProbeFrontEffect
import ProbeMiddleRotation
import ProbeLowerTests as Low
import EMTrackClass
open import ProbeTopMismatch using (connected) renaming (A to Tail)
open import TowerProbeIntegral using (module I)
import ProbeFrontIntegral
import ProbeFrontIdentity

import ProbeResidualSpace

module Over (tower : T₁₂) where
  open StableTimeline.Over tower using (X₃; o₃)
  open ProbeMiddleRotation.Over X₃ o₃ public using (F; Middle)
  open ProbeFrontPath.Over tower public using (k; key; β; tail; Comparison)
  open ProbeFrontEffect.Over tower public using (Source; compare; change; Effect; possible)
  private module Res = ProbeResidualSpace.Over.From X₃ o₃ Tail connected β using (μ)

  Input = (u : typ U⁺) → Middle (fst k u)
  chosen : (w : typ W) → Middle (fst β (fst tail w))
  chosen w = Res.μ (fst tail w)
  f : typ L → typ (K 55)
  f l = fst (o₃ (4 , tt)) (fst (fst key l))
  zero₅ : (u : typ U⁺) → fst I.s (fst c (fst project u)) ≡ 0ₖ 55
  zero₅ u = cong (fst I.s) (cong fst (snd (fst u))) ∙ snd I.s
  module A = ProbeFourthNull.Over.For project f zero₅ using
    (Admissible; Data; Null; path; begin; adjust; compare)
  abstract
    reference : T.∥ A.Data ∥₁
    reference = T.map2 _,_ (ProbeFrontIdentity.Over.possible tower) ProbeFrontIntegral.possible

  f₂ : typ F → typ (K 53)
  f₂ x = fst (o₃ (2 , tt)) (fst x)
  module T₂ = EMTrackMeasurement.Over.Test 51 f₂ to-U (fst k)
    (λ w → fst β (fst tail w)) (λ w → fst (chosen w)) using (Input; value; point; adjust; module Compare)
  a₂ : Input → T₂.Input
  a₂ v u = fst (v u)
  v₂ : Comparison → Input → Low.V 52
  v₂ p v = T₂.value p (a₂ v)
  module D₂ = EMTrackClass.At ℤ/2 51 using (class; module On)

  f₃ : typ F → typ (K 54)
  f₃ x = fst (o₃ (3 , tt)) (fst x)
  module T₃ = EMTrackMeasurement.Over.Test 52 f₃ to-U (fst k)
    (λ w → fst β (fst tail w)) (λ w → fst (snd (chosen w))) using (Input; value; point; adjust; module Compare)
  a₃ : Input → T₃.Input
  a₃ v u = fst (snd (v u))
  v₃ : Comparison → Input → Low.V 53
  v₃ p v = T₃.value p (a₃ v)
  module D₃ = EMTrackClass.At ℤ/2 52 using (class; module On)

  f₄ : typ F → typ (K 55)
  f₄ x = fst (o₃ (4 , tt)) (fst x)
  module T₄ = EMTrackMeasurement.Over.Test 53 f₄ to-U (fst k)
    (λ w → fst β (fst tail w)) (λ w → snd (snd (chosen w))) using (Input; value; point; adjust; module Compare)
  a₄ : Input → T₄.Input
  a₄ v u = snd (snd (v u))
  v₄ : Comparison → Input → Low.V 54
  v₄ p v = T₄.value p (a₄ v)
  module D₄ = EMTrackClass.At ℤ/2 53 using (class; module On)

  Good : Comparison → Input → Type
  Good p v = A.Admissible (a₄ v) × Low.Eligible (v₂ p v) (v₃ p v) (v₄ p v)
  moved : Move → Input → Input
  moved m v u =
    (cong f₂ (change m u) ∙ a₂ v u) ,
    (cong f₃ (change m u) ∙ a₃ v u) ,
    (cong f₄ (change m u) ∙ a₄ v u)
  module Between (m : Move) (v z : Input) where
    δ₂ = D₂.On.difference U⁺ (a₂ v) (a₂ (moved m z))
    δ₃ = D₃.On.difference U⁺ (a₃ v) (a₃ (moved m z))
    δ₄ = D₄.On.difference U⁺ (a₄ v) (a₄ (moved m z))
    Equal = (δ₂ ≡ 0ₕ∙ 52) × (δ₃ ≡ 0ₕ∙ 53) × (δ₄ ≡ 0ₕ∙ 54)
