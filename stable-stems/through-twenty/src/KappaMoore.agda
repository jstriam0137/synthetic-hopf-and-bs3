{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaMoore where

-- The two-cell complex, its small exponents, the controlled Toda lift
-- and the correction which puts it in the kernel of the η-extension.

module Cell where
  -- The two-cell complex used in the construction of κ₇.
  -- Both maps are specified before passing to homotopy classes.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Nat.Order using (_≤_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  open import Cubical.HITs.Susp using (merid)
  import Cubical.HITs.Pushout.Base as P
  import Cubical.HITs.SetTruncation as ST
  open ST using (∣_∣₂)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (isInKer; isInIm)
  open import HigherStems.ScalarComposition using (degree)
  import HigherStems.TodaCofiber as Toda
  import StemSeven.EtaPre as Pre
  open import StableStems.Range using (module Stem)
  open import SuspendedEtaChain using (η₃)
  private η = Stem.suspend 1 η₃
  import EtaDoubleNull
  import JamesExact

  d = degree 9 2
  module C = Toda.For (η 6) d (η 7)
  M = C.Middle.Cofiber
  j = C.Middle.quotient
  q = C.collapse

  α : M →∙ S₊∙ 9
  α = C.extension (EtaDoubleNull.source 6)
  b : S₊∙ 12 →∙ M
  b = C.coextension (EtaDoubleNull.target 7)

  private
    module J = JamesExact.Cell 8 (sphereConnected 10) 8 d using (module At; project)
    abstract
      agrees : q ≡ J.project
      agrees = ΣPathP (funExt (λ { (P.inl tt) → refl ; (P.inr x) → refl ; (P.push y i) → refl }) , refl)

  abstract
    αj : α ∘∙ j ≡ η 6
    αj = C.extension-restrict (EtaDoubleNull.source 6)

    qb : q ∘∙ b ≡ η 8
    qb = C.coextension-collapse (EtaDoubleNull.target 7) ∙ Pre.With.to-normal (η 7)

    exact : (n : ℕ) → suc (suc n) ≤ 20 → (x : fst (π'Gr n M)) →
      isInKer (π'∘∙Hom n q) x → isInIm (π'∘∙Hom n j) x
    exact n range x p = J.At.exact n range x (cong (λ f → fst (π'∘∙Hom n f) x) (sym agrees) ∙ p)

    bottom : (n : ℕ) (v : fst (π'Gr n (S₊∙ 10))) →
      isInKer (π'∘∙Hom n q) (fst (π'∘∙Hom n j) v)
    bottom n = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (constantPointed≡ (q ∘∙ (j ∘∙ u)) (funExt λ _ → sym (merid (pt (S₊∙ 10)))))

module Orders where
  -- Only three small groups of the Moore space enter the lift.
  -- Exactness gives the exponents 4, 1, 2 in degrees 12, 15, 16.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open ST using (∣_∣₂)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.Morphisms using (isInKer; GroupEquiv)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StableStems.Range using (module Stem)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open import RelativeMultiple using (Killed)
  open import CyclicKernelMultiple using (extension)
  import StemSeven.EtaPre as Pre
  open Cell using (M; j; q; b; exact)

  record Bounds : Type₀ where
    field
      four : Killed 4 (π'Gr 11 M)
      trivial : (x : fst (π'Gr 14 M)) → x ≡ 1π' 15
      two : Killed 2 (π'Gr 15 M)
      vanish : (x : fst (Stem.G 7 3)) → Period 30 (Stem.G 7 3) x → isInKer (π'∘∙Hom 18 b) x

  private
    one : {G : Group₀} → isContr (fst G) → Killed 1 G
    one {G} c x = isContr→isProp c _ _

  module From (second : Killed 2 (Stem.G 2 6)) (first : Killed 2 (Stem.G 1 8))
    (fourth : isContr (fst (Stem.G 4 5))) (fifth : (k : ℕ) → isContr (fst (Stem.G 5 k)))
    (sixth : Killed 2 (Stem.G 6 2)) (seventh : GroupEquiv (ℤGroup/ 240) (Stem.G 7 3)) where
    private
      G = π'Gr 18 M
      f = π'∘∙Hom 18 b
      module C = Chart 239 (Stem.G 7 3) seventh using (divide)
      e = fst (Stem.step 7 2)

      abstract
        four : Killed 4 (π'Gr 11 M)
        four = extension (π'∘∙Hom 11 j) (π'∘∙Hom 11 q) (exact 11 (7 , refl)) 2 2 second first

        trivial : (x : fst (π'Gr 14 M)) → x ≡ 1π' 15
        trivial x = sym (GroupStr.·IdR (snd (π'Gr 14 M)) x)
          ∙ extension (π'∘∙Hom 14 j) (π'∘∙Hom 14 q) (exact 14 (4 , refl)) 1 1
            (one {G = Stem.G 5 3} (fifth 3)) (one {G = Stem.G 4 5} fourth) x

        two : Killed 2 (π'Gr 15 M)
        two = extension (π'∘∙Hom 15 j) (π'∘∙Hom 15 q) (exact 15 (3 , refl)) 2 1
          sixth (one {G = Stem.G 5 4} (fifth 4))

        pre : (x : fst (Stem.G 7 2)) → Period 4 G (fst f (fst e x))
        pre = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          send {n = 4} (Pre.With.At.by u M) ∣ b ∣₂ (four ∣ b ∣₂)

        all : (x : fst (Stem.G 7 3)) → Period 4 G (fst f x)
        all x = subst (λ y → Period 4 G (fst f y)) (secEq e x) (pre (invEq e x))

        vanish : (x : fst (Stem.G 7 3)) → Period 30 (Stem.G 7 3) x → isInKer f x
        vanish x p = cong (fst f) (sym (snd sol)) ∙ homPresℤ· f z (pos 8)
          ∙ multiply G (fst f z) 2 4 ∙ cong (pos 2 ℤ[ G ]·_) (all z) ∙ rUnitℤ· G _
          where
          sol : Σ[ z ∈ fst (Stem.G 7 3) ] pos 8 ℤ[ Stem.G 7 3 ]· z ≡ x
          sol = C.divide 29 8 refl x p
          z : fst (Stem.G 7 3)
          z = fst sol

    bounds : Bounds
    bounds = record { four = four ; trivial = trivial ; two = two ; vanish = vanish }

module Lifting where
  -- A specified lift to the mod-two Moore space. We suspend the
  -- right nullhomotopy seven times from S⁵. This bounds its change
  -- by 30, small enough to disappear after postcomposition with b.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open ST using (∣_∣₂)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import HigherStems.ScalarComposition using (degree; source-degree)
  open import HigherStems.TodaNaturality using (module Post)
  import HigherStems.Toda as Toda
  open import RelativeMultiple using (Killed)
  open import ThreeByThree using (send)
  open import SuspendedClasses using (module Right)
  open Cell using (M; b; q; qb)
  open Orders using (Bounds)
  import LiteralRise
  import TodaSelection

  module At (v : S₊∙ 8 →∙ S₊∙ 5) (w : S₊∙ 11 →∙ S₊∙ 8) where
    tail = w ∘∙ degree 10 2
    module R = TodaSelection.Order.Along v tail using (F; Null; R; delta; order; suspend)
    middle = R.F 7
    last = R.R 7
    module B = TodaSelection.Selected.For b middle last
    module Top = Toda.Bracket (q ∘∙ b) middle last
    module W = LiteralRise.From 10 (S₊∙ 8)
    module V = LiteralRise.From 7 (S₊∙ 5)

    module From (bounds : Bounds) (low : Killed 2 (π'Gr 10 (S₊∙ 5)))
      (up : Killed 30 (π'Gr 11 (S₊∙ 5))) where
      private
        module P = Bounds bounds using (trivial; two; vanish)
        module A = B.With (R.suspend 7) using (Right; choose)
        module N = Post q b middle last using (member)
        abstract
          left : B.Left
          left u = cong (fst f) (W.compare 8 tail
              ∙ cong (fst (W.rise 8)) (source-degree 10 2 w)
              ∙ homPresℤ· (W.rise 8) ∣ w ∣₂ (pos 2)
              ∙ cong (pos 2 ℤ[ π'Gr 18 (S₊∙ 16) ]·_) (sym (W.compare 8 w)))
            ∙ homPresℤ· f ∣ W.literal 8 w ∣₂ (pos 2)
            ∙ send {n = 2} (Right.pre (W.literal 7 w) M) ∣ u ∣₂ (P.two ∣ u ∣₂)
            where
            f : Cubical.Algebra.Group.Morphisms.GroupHom (π'Gr 18 (S₊∙ 16)) (π'Gr 18 M)
            f = π'∘∙Hom 18 u

          right : A.Right
          right p r = P.vanish _ (R.order 30 7 p r (up (R.delta 0 p r)))

          base-null : T.∥ R.Null 0 ∥₁
          base-null = Iso.fun ST.PathIdTrunc₀Iso
            (cong ∣_∣₂ (sym (∘∙-assoc v w (degree 10 2)))
              ∙ source-degree 10 2 (v ∘∙ w) ∙ low ∣ v ∘∙ w ∣₂)

      abstract
        candidate : B.Candidate
        candidate = A.choose left right
          (Iso.fun ST.PathIdTrunc₀Iso (P.trivial ∣ b ∘∙ middle ∣₂)) base-null

        projects : Top.Member (fst (π'∘∙Hom 18 q) (fst candidate))
        projects = N.member (fst candidate) (snd candidate)

module Projection where
  -- A choice in ⟨b,ν,2ν⟩ projects outside the η-image.
  -- First move the two onto the middle factor one sphere lower.
  -- The resulting cone test is the same one used for ε.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  open import Cubical.Data.Empty using (isProp⊥)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open ST using (∣_∣₂)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
  open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
  open import StableStems.Range using (module Stem)
  open import SuspendedEtaChain using (η₃)
  open import SuspendedClasses using (normalize)
  open import RelativeMultiple using (Killed)
  open Cell using (b; q; qb)
  import TodaPostExclusion as Ex
  import TodaCoset
  import TodaLifting
  import TodaSuspension
  import HigherStems.Toda as Toda
  open IsGroupHom

  private
    η = Stem.suspend 1 η₃
    module C = PointedArrow (η 7) using (quotient; quotient-null)
    i = π'∘∙Hom 17 C.quotient
    e = fst (Stem.step 7 2)
    E = fst (Stem.step 8 0)
    post = π'∘∙Hom 17 (η 7)
    module X = Ex.Step {m = 17} (η 7) using (module With; next)
    module Y = X.With (λ z → T.∣ invEq e z , secEq e z ∣₁) (λ {x} {y} p → sym (retEq E x) ∙ cong (invEq E) p ∙ retEq E y)
      using (negative)

    abstract
      kill : (x : fst (Stem.G 7 2)) → isInKer i (fst post x)
      kill = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂
        (constantPointed≡ (C.quotient ∘∙ (η 7 ∘∙ u))
          (funExt λ x → cong (λ z → fst z (fst u x)) C.quotient-null))

  module At (v : S₊∙ 8 →∙ S₊∙ 5) (w : S₊∙ 11 →∙ S₊∙ 8)
    (g : S₊∙ 14 →∙ S₊∙ 11) (r : S₊∙ 16 →∙ S₊∙ 13) where
    module A = Lifting.At v w
    h = suspMap 15 r
    s = degree 13 2
    private module Slide = TodaLifting.Right (η 7) g s h using (module Source; module Target; member)
    module Source = Slide.Source
    module Raise = TodaSuspension.Between (η 7) g (s ∘∙ h) using (member-at)
    module Top = Toda.Bracket (η 8) A.middle A.last
    module Coset = TodaCoset.For (η 8) A.middle A.last using (pre)
    module Test = Ex.Triple (η 8) A.middle A.last

    module From (middle : ∣ A.V.literal 6 v ∣₂ ≡ ∣ g ∣₂) (tail : ∣ A.W.literal 6 w ∣₂ ≡ ∣ h ∣₂)
      (four : isContr (fst (Stem.G 4 4))) (five : isContr (fst (Stem.G 5 4)))
      (six : Killed 2 (Stem.G 6 3))
      (detected : (x : Slide.Target.Classes) → Slide.Target.Member x → ¬ isInKer i x) where
      private
        abstract
          right : ∣ s ∘∙ h ∣₂ ≡ ∣ A.W.literal 6 A.tail ∣₂
          right = target-degree r 2 ∙ cong (pos 2 ℤ[ Stem.G 3 9 ]·_) (sym tail ∙ A.W.compare 6 w)
            ∙ sym (homPresℤ· (A.W.rise 6) ∣ w ∣₂ (pos 2))
            ∙ cong (fst (A.W.rise 6)) (sym (source-degree 10 2 w))
            ∙ sym (A.W.compare 6 A.tail)

          exists : T.∥ Source.Candidate ∥₁
          exists = Source.from-null-classes (isContr→isProp four _ _)
            (cong (fst (π'∘∙Hom 16 g)) (target-degree r 2)
              ∙ homPresℤ· (π'∘∙Hom 16 g) ∣ h ∣₂ (pos 2) ∙ six ∣ g ∘∙ h ∣₂)

          below : (x : Source.Classes) → Source.Member x → ¬ isInIm post x
          below x p t = T.rec isProp⊥ (λ { (z , a) →
            detected x (Slide.member x p) (cong (fst i) (sym a) ∙ kill z) }) t

          above : (z : Source.Candidate) → Top.Candidate
          above (x , p) = _ , Raise.member-at (η 8) A.middle A.last
            (cong ∣_∣₂ (normalize 10 (η 7)))
            (cong ∣_∣₂ (normalize 13 g)
              ∙ cong (fst (suspMapπ'Hom 13)) (sym middle)
              ∙ cong ∣_∣₂ (sym (normalize 13 (A.V.literal 6 v))))
            (cong ∣_∣₂ (normalize 16 (s ∘∙ h))
              ∙ cong (fst (suspMapπ'Hom 16)) right
              ∙ cong ∣_∣₂ (sym (normalize 16 (A.W.literal 6 A.tail)))) x p

      abstract
        outside : (y : A.Top.Classes) → A.Top.Member y → ¬ isInIm X.next y
        outside y t c = T.rec isProp⊥ (λ z →
          Test.exclude (λ a → cong (fst Coset.pre) (isContr→isProp five a (1π' 16))
              ∙ pres1 (snd Coset.pre)) (above z) (Y.negative (fst z) (below (fst z) (snd z)))
            y (subst (λ f → Toda.Bracket.Member f A.middle A.last y) qb t) c) exists

module Correction where
  -- For twice the extension, the chosen nullhomotopy of 2η₉ fixes
  -- a factor on the top cell. This factor is either zero or η₉η₁₀.
  -- In particular, its composite with every S¹⁹-class vanishes.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open ST using (∣_∣₂)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import HigherStems.ScalarComposition using (degree; target-degree)
  open import StableStems.Range using (module Stem)
  open import SuspendedEtaChain using (η₃)
  open import ThreeByThree using (Period)
  open Cell using (d; j; q; α; αj; M; bottom)
  import EtaDoubleNull
  import PointedCofiberFactor
  open IsGroupHom

  private
    η = Stem.suspend 1 η₃

  two = degree 8 2
  four = two ∘∙ two

  private
    trivial : (two ∘∙ α) ∘∙ j ≡ const∙ _ _
    trivial = ∘∙-assoc two α j ∙ cong (two ∘∙_) αj ∙ EtaDoubleNull.target 6
    module P = PointedCofiberFactor.At d (two ∘∙ α) trivial using (factor; triangle)

  v : S₊∙ 11 →∙ S₊∙ 9
  v = P.factor
  end = two ∘∙ v

  abstract
    triangle : four ∘∙ α ≡ end ∘∙ q
    triangle = ∘∙-assoc two two α ∙ cong (two ∘∙_) P.triangle ∙ sym (∘∙-assoc two v q)

  G = π'Gr 18 M
  X = π'Gr 18 (S₊∙ 10)
  Y = π'Gr 18 (S₊∙ 9)
  Z = π'Gr 18 (S₊∙ 11)
  read = π'∘∙Hom 18 α
  top = π'∘∙Hom 18 q
  post = π'∘∙Hom 18 (η 6)
  next = π'∘∙Hom 18 (η 7)
  up = suspMapπ'Hom {A = S₊∙ 8} 17

  Cases : Type₀
  Cases = (∣ v ∣₂ ≡ 1π' 11) ⊎ (∣ v ∣₂ ≡ ∣ η 6 ∘∙ η 7 ∣₂)

  abstract
    contract : Cases → T.∥ end ≡ const∙ _ _ ∥₁
    contract (inl a) = Iso.fun ST.PathIdTrunc₀Iso
      (cong (fst (π'∘∙Hom 10 two)) a ∙ pres1 (snd (π'∘∙Hom 10 two)))
    contract (inr a) = Iso.fun ST.PathIdTrunc₀Iso
      (cong (fst (π'∘∙Hom 10 two)) a ∙ cong ∣_∣₂ (sym (∘∙-assoc two (η 6) (η 7))
        ∙ cong (_∘∙ η 7) (EtaDoubleNull.target 6)
        ∙ constantPointed≡ (const∙ _ _ ∘∙ η 7) refl))

  module From (cases : Cases) (onto : isSurjective up)
    (vanishes : (z : fst Z) → isInKer (compGroupHom next post) z)
    (section : (x : fst Y) → Period 2 Y x → Σ[ u ∈ fst X ] fst post u ≡ x) where
    private
      module A = GroupStr (snd G)
      module B = GroupStr (snd Y)
      module C = GroupStr (snd Z)
      fold = π'∘∙Hom 18 two
      include = π'∘∙Hom 18 j

      abstract
        doubles : (x : fst Y) → fst fold x ≡ pos 2 ℤ[ Y ]· x
        doubles x = T.rec (B.is-set _ _) (λ { (w , t) → cong (fst fold) (sym t)
          ∙ on-suspension w ∙ cong (pos 2 ℤ[ Y ]·_) t }) (onto x)
          where
          on-suspension : (w : fst (π'Gr 17 (S₊∙ 8))) → fst fold (fst up w) ≡ pos 2 ℤ[ Y ]· fst up w
          on-suspension = ST.elim (λ _ → ST.isSetPathImplicit) λ u → target-degree u 2

        off : Cases → (z : fst Z) → isInKer (π'∘∙Hom 18 v) z
        off (inl t) = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong (ST.map (_∘∙ u)) t ∙ cong ∣_∣₂ (constantPointed≡ (const∙ _ _ ∘∙ u) refl)
        off (inr t) = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong (ST.map (_∘∙ u)) t ∙ cong ∣_∣₂ (∘∙-assoc (η 6) (η 7) u) ∙ vanishes ∣ u ∣₂

        involution : (x : fst G) → Period 2 Y (fst read x)
        involution = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          sym (doubles ∣ α ∘∙ u ∣₂) ∙ cong ∣_∣₂
            (sym (∘∙-assoc two α u) ∙ cong (_∘∙ u) P.triangle ∙ ∘∙-assoc v q u)
          ∙ off cases ∣ q ∘∙ u ∣₂

        restrict : (y : fst X) → fst read (fst include y) ≡ fst post y
        restrict = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong ∣_∣₂ (sym (∘∙-assoc α j u) ∙ cong (_∘∙ u) αj)

    abstract
      correct : (x : fst G) → Σ[ y ∈ fst G ] Σ[ p ∈ isInKer read y ] fst top y ≡ fst top x
      correct x = (x A.· A.inv (fst include u)) ,
        pres· (snd read) _ _ ∙ cong (fst read x B.·_) (presinv (snd read) _
          ∙ cong B.inv (restrict u ∙ snd s)) ∙ B.·InvR _ ,
        pres· (snd top) _ _ ∙ cong (fst top x C.·_) (presinv (snd top) _
          ∙ cong C.inv (bottom 18 u) ∙ GroupTheory.inv1g Z) ∙ C.·IdR _
        where
        s : Σ[ u ∈ fst X ] fst post u ≡ fst read x
        s = section (fst read x) (involution x)
        u : fst X
        u = fst s
