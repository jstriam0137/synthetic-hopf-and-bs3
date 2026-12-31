{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MuSeventeen where

module Correction where
  -- An element which doubles into a divisible subgroup can be
  -- corrected by that subgroup to have period two. This adjustment
  -- is invisible under a separated observation.
  open import Cubical.Foundations.Prelude hiding (lift; Lift)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
  open import DyadicPowers using (module Op)
  open import TowerEstimate using (Separated)
  open import StemSeven.TorsionTransfer using (Comm)
  open import DyadicPowers using (module At)
  open IsGroupHom

  abstract
    step : {A B C : Group₀} (p : GroupHom B A) (q : GroupHom C B) →
      ((x : fst B) → isInIm q (Op.twice B x)) →
      (x : fst A) → isInIm p x → isInIm (compGroupHom q p) (Op.twice A x)
    step {A} p q h x = T.rec T.squash₁ λ { (u , e) →
      T.map (λ { (v , t) → v , cong (fst p) t ∙ pres· (snd p) u u
        ∙ cong (Op.twice A) e }) (h u) }

  module AtLayer {A B C F : Group₀} (comm : Comm B)
    (p : GroupHom B A) (q : GroupHom C B) (r : GroupHom B F)
    (ker : (x : fst B) → isInKer r x → isInIm q x)
    (div : Op.Halves C) (sep : Separated p) where
    private
      module X = GroupStr (snd A)
      module Y = GroupStr (snd B)
      module M = At (Group→AbGroup B comm)
    Mark : fst A → Type
    Mark a = T.∥ Σ[ b ∈ fst B ] (fst p b ≡ a) × (Op.twice B b ≡ Y.1g) × (¬ isInKer r b) ∥₁
    private
      abstract
        adjust : (a : fst A) → ¬ (a ≡ X.1g) → (b : fst B) → fst p b ≡ a →
          (c : fst C) → fst q (Op.twice C c) ≡ Op.twice B b → Mark a
        adjust a nz b e c h = T.∣ z , equal , twice , outside ∣₁
          where
          u z : fst B
          u = fst q c
          z = b Y.· Y.inv u
          equal : fst p z ≡ a
          equal = pres· (snd p) b (Y.inv u) ∙ cong₂ X._·_ e
            (presinv (snd p) u ∙ cong X.inv (sep q div c)) ∙
            cong (a X.·_) (sym (X.·IdL _) ∙ X.·InvR _) ∙ X.·IdR _
          twice : Op.twice B z ≡ Y.1g
          twice = pres· (snd (M.mul 1)) b (Y.inv u)
            ∙ cong₂ Y._·_ (sym h ∙ pres· (snd q) c c) (presinv (snd (M.mul 1)) u)
            ∙ Y.·InvR _
          outside : ¬ isInKer r z
          outside h′ = T.rec Empty.isProp⊥ (λ { (v , d) →
            nz (sym equal ∙ cong (fst p) (sym d) ∙ sep q div v) }) (ker z h′)

    abstract
      lift : ((x : fst B) → isInIm q (Op.twice B x)) →
        (a : fst A) → ¬ (a ≡ X.1g) → isInIm p a → Mark a
      lift h a nz = T.rec T.squash₁ λ { (b , e) → T.rec T.squash₁
        (λ { (u , d) → T.rec T.squash₁ (λ { (c , k) →
          adjust a nz b e c (cong (fst q) k ∙ d) }) (div u) }) (h b) }

module Last where
  -- The marked 16ρ₂ admits a period-two lift detected on the
  -- last line of the stem-fifteen tower.
  open import Cubical.Foundations.Prelude hiding (lift; Lift)
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'-comm)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import BinaryTowerLES using (V; module Op)
  open import DyadicPowers using (dyadic; natural)
  open import SeparatedQuotients using (bounded)
  open import StableTower
  open import FifteenPrimary using (K; exponent; module Sphere)
  open import RhoOrder using (ρ; binary; long; module Saturation)
  import FifteenLongAxis
  import FifteenDoubles
  import AdamsDoubleReadout as Read
  import StableTimeline
  open ST using (∣_∣₂)
  open IsGroupHom

  X = V 60 (S₊∙ 46)
  ρ₂ = fst Sphere.put binary
  sixteen = dyadic X 4 ρ₂

  abstract
    period : dyadic X 5 ρ₂ ≡ 1π' 61
    period = sym (natural Sphere.put 5 binary) ∙
      cong (fst Sphere.put) (fst (FifteenLongAxis.independent binary long)) ∙ pres1 (snd Sphere.put)

  module Over (t : T₁₂) where
    open StableTimeline.Over t using
      (module B₅; module D₅; module B₆; module D₆; module B₇; module D₇; X₈; module B₈; module D₈;
       h₁; v₉)
    open FifteenDoubles.Over t using (module L₈; a₈)
    p₅ = Saturation.Over.down t
    p₆ = compGroupHom (B₅.proj 60) p₅
    p₇ = compGroupHom (B₆.proj 60) p₆
    p₈ = compGroupHom (B₇.proj 60) p₇
    private
      q = compGroupHom p₈ Sphere.binary
      module A = Correction.AtLayer (π'-comm 59 {A = X₈}) q (B₈.proj 60)
        L₈.r (L₈.kernel tt) v₉ (bounded 6 q (λ v → exponent (fst q v)))

      abstract
        begin : isInIm p₅ (dyadic X 1 ρ)
        begin = Saturation.Over.lift t (dyadic X 1 ρ)
          (cong (dyadic K 4) (natural Sphere.binary 1 ρ)
            ∙ fst (FifteenLongAxis.independent binary long))

        next : isInIm p₈ (dyadic X 4 ρ)
        next = Correction.step p₇ (B₇.proj 60) (D₇.doubled 59) (dyadic X 3 ρ)
          (Correction.step p₆ (B₆.proj 60) (D₆.doubled 59) (dyadic X 2 ρ)
            (Correction.step p₅ (B₅.proj 60) (D₅.doubled 59) (dyadic X 1 ρ) begin))

        mark : A.Mark (dyadic K 4 binary)
        mark = A.lift (D₈.doubled 59) (dyadic K 4 binary) long (T.map (λ { (v , e) →
          v , cong (fst Sphere.binary) e ∙ natural Sphere.binary 4 ρ }) next)

        identify : (v : π' 61 X₈) → fst q v ≡ dyadic K 4 binary →
          Op.twice (V 60 X₈) v ≡ 1π' 61 → fst p₈ v ≡ sixteen
        identify v e d = sym (Sphere.read _ T.∣ 1 ,
          sym (pres· (snd p₈) v v) ∙ cong (fst p₈) d ∙ pres1 (snd p₈) ∣₁)
          ∙ cong (fst Sphere.put) e ∙ natural Sphere.put 4 binary

    Lift = Σ[ u ∈ (S₊∙ 61 →∙ X₈) ] Read.At.Reads 59 u a₈ ×
      (Op.twice (V 60 X₈) ∣ u ∣₂ ≡ 1π' 61) × (fst p₈ ∣ u ∣₂ ≡ sixteen)
    private
      abstract
        choose : (v : π' 61 X₈) → ¬ isInKer L₈.r v →
          Op.twice (V 60 X₈) v ≡ 1π' 61 → fst p₈ v ≡ sixteen → T.∥ Lift ∥₁
        choose = ST.elim (λ _ → isProp→isSet
          (isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → T.squash₁))
          (λ u h b p → T.∣ u , h , b , p ∣₁)

    abstract
      lift : T.∥ Lift ∥₁
      lift = T.rec T.squash₁ (λ { (v , e , d , nz) → choose v nz d (identify v e d) }) mark

module Moore where
  -- The row (9,26) restricts to Sq² Sq¹ on the Moore coextension
  -- of η. Its remaining term starts strictly below the bottom cell.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.List using ([]; _∷_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Nat.Order using (<-+ˡ)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
  import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
  open import SteenrodChains using (Chain; _#_)
  open import AdamsTerms using (module At)
  open import FreeSteenrodLayer using (module Layer)
  open import StableProfiles using (P8; R9)
  open import StableTower
  open import HopfWitnesses using (η₆₁; eta62)
  import AdamsDoubleReadout as Read
  import StableTimeline
  import RestrictRow
  import MooreBracketRead
  open ST using (∣_∣₂)

  module By = MooreBracketRead.By 59 η₆₁
  open By public using (module Cone; module M)
  private
    module E = Layer P8 37 using (module C; L; expression; fundamental; term)
    module R = RestrictRow.AtLayer P8 36 26
    head = 1 # (2 ∷ 1 ∷ [])
    tail : Chain
    tail = 0 # (18 ∷ []) ∷ []

    abstract
      first : E.term 26 head ≡ Sq.SqRed⁺ 62 2 (Sq.SqRed⁺ 61 1 (E.fundamental 1))
      first = At.R.faithful E.L 64 _ _ (E.C.actual 26 head refl
        ∙ sym (At.R.word-agrees E.L 61 (2 ∷ 1 ∷ []) (E.fundamental 1)))

      leading : (r : M.Right) (z : M.Over.A.Cofiber r →∙ E.L) →
        coHomFun∙ 64 z (E.expression 26 (R9 1)) ≡
          Sq.SqRed⁺ 62 2 (Sq.SqRed⁺ 61 1 (coHomFun∙ 61 z (E.fundamental 1)))
      leading r z = R.On.leading 23 (3 , refl) {M.Over.A.Cofiber r}
          (λ i j → M.Over.small r _ (<-+ˡ {k = 38} j)) z head tail tt
        ∙ cong (coHomFun∙ 64 z) first
        ∙ Sq.SqRed⁺-natural 62 2 z (Sq.SqRed⁺ 61 1 (E.fundamental 1))
        ∙ cong (Sq.SqRed⁺ 62 2) (Sq.SqRed⁺-natural 61 1 z (E.fundamental 1))

  module Over (t : T₁₂) where
    open StableTimeline.Over t using (t₉; t₈; X₈; o₈; module B₈; o₉)
    private module R₉′ = Step₉.M.B (x₈ t₈) using (incidence; boundary)
    module A = By.At B₈.S.q (E.fundamental 1)
    module Readout = A.Step ∣ o₉ (1 , tt) ∣₂ (E.expression 26 (R9 1))
      (R₉′.incidence (snd t₉) (1 , tt)) eta62 refl refl (λ r z p → sym (leading r z) ∙ p)
    abstract
      base : A.y ≡ ∣ o₈ (1 , tt) ∣₂
      base = Read.Component.reads P8 37 X₈ o₈ (1 , tt)

-- The filtration-nine class in stem seventeen is a member of
-- ⟨16ρ₂,2,η⟩. This identifies the particular class needed below
-- without claiming that the whole bracket is single-valued.
open import Cubical.Foundations.Prelude hiding (lift; Lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
open import StableStems.ClassicalLow using (first)
open import StemSeven.Cyclic120 using (module Chart)
open import StablePrecomposition using (module StableRight)
open import BinaryTowerLES using (V; module SphereDouble; module Observation)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StableTower
open import HopfWitnesses using (η₆₁)
open Last using (sixteen)
open Moore using (module Cone; module M)
open Cone public using (two)
import AdamsDoubleReadout as Read
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import TodaIndeterminacy
import TodaPostcomposition
import StableTimeline
import LiftRepresentatives
import SeventeenTailInjection
import SeventeenFiltrationLine as Line
open ST using (∣_∣₂)
open IsGroupHom

μ = Line.generator

Member : {X : Pointed₀} → π' 61 X → π' 63 X → Type
Member {X} a x = T.∥ Σ[ u ∈ (S₊∙ 61 →∙ X) ] (∣ u ∣₂ ≡ a) × Toda.Bracket.Member u two η₆₁ x ∥₁

private
  module A = GroupStr (snd (V 61 (S₊∙ 61)))
  e = ∣ idfun∙ (S₊∙ 61) ∣₂
  abstract
    right : T.∥ M.Right ∥₁
    right = Iso.fun ST.PathIdTrunc₀Iso
      (pres· (snd (StableRight.precompose 1 58 η₆₁ (S₊∙ 61))) e e
        ∙ cong₂ A._·_ (cong ∣_∣₂ (∘∙-idʳ η₆₁)) (cong ∣_∣₂ (∘∙-idʳ η₆₁))
        ∙ cong (∣ η₆₁ ∣₂ A.·_) (sym (A.·IdR ∣ η₆₁ ∣₂)) ∙ Chart.period 1 _ (first 58) ∣ η₆₁ ∣₂)

    post : {X Y : Pointed₀} (p : X →∙ Y) {a : π' 61 X} {x : π' 63 X} →
      Member {X} a x → Member {Y} (fst (π'∘∙Hom 60 p) a) (fst (π'∘∙Hom 62 p) x)
    post p {x = x} = T.map (λ { (v , t , m) → p ∘∙ v ,
      cong (fst (π'∘∙Hom 60 p)) t , Natural.Post.member p v two η₆₁ x m })

  Carries : {X : Pointed₀} → GroupHom (V 60 X) (V 60 (S₊∙ 46)) →
    GroupHom (V 62 X) (V 62 (S₊∙ 46)) → Type
  Carries {X} p q = (a : π' 61 X) (x : π' 63 X) → Member {X} a x →
    Member {S₊∙ 46} (fst p a) (fst q x)

  abstract
    extend : {X Y : Pointed₀} (f : X →∙ Y)
      (p : GroupHom (V 60 Y) (V 60 (S₊∙ 46)))
      (q : GroupHom (V 62 Y) (V 62 (S₊∙ 46))) →
      Carries {Y} p q →
      Carries {X} (compGroupHom (π'∘∙Hom 60 f) p) (compGroupHom (π'∘∙Hom 62 f) q)
    extend f p q h a x m = h (fst (π'∘∙Hom 60 f) a) (fst (π'∘∙Hom 62 f) x) (post f {a} {x} m)

  module Over (t : T₁₂) where
    open StableTimeline.Over t
    open Last.Over t using (p₅; p₆; p₇; p₈; Lift; lift)
    open SeventeenTailInjection.Over t using (f₁; f₂; f₃; f₄; f₅; f₆; f₇; f₈)
    open Moore.Over t using (module Readout; base)
    module L = C₈.Axis (2 , tt) using (kernel; r)
    p₁ = B₀.proj 60
    p₂ = compGroupHom (B₁.proj 60) p₁
    p₃ = compGroupHom (B₂.proj 60) p₂
    p₄ = compGroupHom (B₃.proj 60) p₃
    abstract
      down₁ : Carries {X₁} p₁ f₁
      down₁ a x = post B₀.S.projection {a} {x}

      down₂ : Carries {X₂} p₂ f₂
      down₂ = extend {X₂} {X₁} B₁.S.projection p₁ f₁ down₁

      down₃ : Carries {X₃} p₃ f₃
      down₃ = extend {X₃} {X₂} B₂.S.projection p₂ f₂ down₂

      down₄ : Carries {X₄} p₄ f₄
      down₄ = extend {X₄} {X₃} B₃.S.projection p₃ f₃ down₃

      down₅ : Carries {X₅} p₅ f₅
      down₅ = extend {X₅} {X₄} B₄.S.projection p₄ f₄ down₄

      down₆ : Carries {X₆} p₆ f₆
      down₆ = extend {X₆} {X₅} B₅.S.projection p₅ f₅ down₅

      down₇ : Carries {X₇} p₇ f₇
      down₇ = extend {X₇} {X₆} B₆.S.projection p₆ f₆ down₆

      down : Carries {X₈} p₈ f₈
      down = extend {X₈} {X₇} B₇.S.projection p₇ f₇ down₇

    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.Algebra.Group.Morphisms using (isInKer)
    module L₉ = C₉.Axis (1 , tt) using (r)
    Seen : π' 63 X₈ → Type
    Seen x = T.∥ Σ[ v ∈ π' 63 X₉ ] (¬ isInKer L₉.r v) ×
      (fst (B₈.proj 62) v ≡ x) ∥₁
    abstract
      publish : (x : π' 63 X₈) → Seen x → Line.Late (fst f₈ x)
      publish x = T.map λ { (w , a , e) → t , T.∣ w , a , cong (fst f₈) e ∣₁ }

      transfer : (a : π' 61 X₈) (x : π' 63 X₈) → fst p₈ a ≡ sixteen → Seen x →
        Member {X₈} a x → Member {X₀} sixteen μ
      transfer a x p obs m = subst2 (Member {X₀}) p
        (Line.unique (fst f₈ x) μ (publish x obs) Line.late) (down a x m)

      detect : (v : S₊∙ 63 →∙ X₉) → Read.At.Reads 61 v ∣ o₉ (1 , tt) ∣₂ →
        (w : S₊∙ 63 →∙ X₈) → B₈.S.projection ∘∙ v ≡ w → Seen ∣ w ∣₂
      detect v h w e = T.∣ ∣ v ∣₂ , h , cong ∣_∣₂ e ∣₁

    module Given (s : Lift) where
      u = fst s
      module J = TodaIndeterminacy.Spheres u two η₆₁ using (module Triple; compare)
      open J.Triple using (Left; Right; extension; coextension; value)
      module W = TodaPostcomposition.Along u (idfun∙ (S₊∙ 61)) u (∘∙-idˡ u) two η₆₁ using (same)

      abstract
        left : T.∥ Left ∥₁
        left = Iso.fun ST.PathIdTrunc₀Iso
          (cong ∣_∣₂ (SphereDouble.double 59 u) ∙ fst (snd (snd s)))

        vanishes : (l : Left) (r : Right) → fst L.r (value l r) ≡ 1π' 63
        vanishes l r = cong ∣_∣₂ (sym (∘∙-assoc (o₈ (2 , tt)) (extension l) (coextension r)))
          ∙ cong (fst (coHomHom∙ {G = ℤ/2} 63 (coextension r)))
            (Cone.Support.vanishes 61 (λ h → <→≢ (0 , refl) (sym h))
              (λ h → <→≢ (1 , refl) (sym h)) ∣ o₈ (2 , tt) ∘∙ extension l ∣₂)
          ∙ pres1 (snd (coHomHom∙ {G = ℤ/2} 63 (coextension r)))

        bottom : (l : Left) → Read.At.Reads 59 (extension l ∘∙ Cone.C.quotient) (Moore.Over.A.y t)
        bottom l = subst2 (Read.At.Reads 59 {X₈})
          (sym (Cone.C.specified-extension-codomain u l)) (sym base) (fst (snd s))

        reads : (l : Left) (r : Right) (w : S₊∙ 63 →∙ X₉) →
          B₈.S.projection ∘∙ w ≡ extension l ∘∙ coextension r →
          Read.At.Reads 61 w ∣ o₉ (1 , tt) ∣₂
        reads l r w a = Readout.reads (extension l) r w
          (a ∙ cong (extension l ∘∙_) (W.same r)) (bottom l)

        late : (l : Left) (r : Right) → Seen (value l r)
        late l r = T.rec T.squash₁ (λ { (v , z) → T.rec T.squash₁
          (λ { ((w , a) , _) → detect w (reads l r w a) (extension l ∘∙ coextension r) a })
          (LiftRepresentatives.Along.realize 62 B₈.S.projection
            (extension l ∘∙ coextension r) v z) }) (L.kernel tt (value l r) (vanishes l r))

        obtain : Member {S₊∙ 46} sixteen μ
        obtain = T.rec2 T.squash₁ (λ l r → transfer ∣ u ∣₂ (value l r)
          (snd (snd (snd s))) (late l r) T.∣ u , refl , T.∣ (l , r) , sym (J.compare l r) ∣₁ ∣₁)
          left right

    abstract
      obtain : Member {S₊∙ 46} sixteen μ
      obtain = T.rec T.squash₁ Given.obtain lift

abstract
  member : Member {S₊∙ 46} sixteen μ
  member = T.rec T.squash₁ Over.obtain exists₁₂
