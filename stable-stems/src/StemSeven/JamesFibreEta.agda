{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesFibreEta where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms
import JamesRimPrimaryLift as J

private
  module JamesTwoLift where
    -- The inclusion J₂(S²) → ΩS³ is onto also in dimension 6.
    -- The degree-three relative class detects infinite order in the image
    -- of the third attaching sphere.  Its cyclic source must then inject.
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Data.Int using (ℤ; pos; ·suc→0; ·Comm; isSetℤ; n+z≡z→n≡0)
    open import Cubical.HITs.Sn using (S₊∙; ptSn)
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
    open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·; ℤ·≡·)
    open import HopfKernel.AttachmentKernel using (post-surjective)
    open import HopfStable.PositiveHopf using (degree-basis)
    import JamesRimFiniteStage as F
    import ThirdJamesFiniteNull as Fin
    import ThirdJamesCharacteristicCover as C
    import RelativeBottomCollapse as B
    import RelativeCoverDegree as Cal
    import MetastableEtaClassification as Eta
    open import StemThree.RelativeThreeCoordinate using (relative-three)

    private
      open IsGroupHom

      -- The two possible values of a class in π₆(S⁴) give no integer character.
      torsion : (h : GroupHom (π'Gr 5 (S₊∙ 4)) ℤGroup) (x : π' 6 (S₊∙ 4)) →
        fst h x ≡ pos 0
      torsion h x = PT.rec (isSetℤ _ _) (λ { (inl p) → cong (fst h) p ∙ pres1 (snd h)
        ; (inr p) → PT.rec (isSetℤ _ _) (cases p) (choice (x · x)) }) (choice x)
        where
        open GroupStr (snd (π'Gr 5 (S₊∙ 4))) using (_·_)
        y = ST.∣ Eta.η₄η₅ ∣₂
        choice : (a : π' 6 (S₊∙ 4)) → PT.∥ (a ≡ 1π' 6) ⊎ (a ≡ y) ∥₁
        choice = ST.elim (λ _ → isProp→isSet PT.squash₁) λ f →
          PT.map (λ { (inl p) → inl (cong ST.∣_∣₂ p)
                    ; (inr p) → inr (cong ST.∣_∣₂ p) }) (Eta.six-four f)
        cases : x ≡ y → (x · x ≡ 1π' 6) ⊎ (x · x ≡ y) → fst h x ≡ pos 0
        cases _ (inl q) = ·suc→0 (fst h x) 1
          (·Comm (fst h x) (pos 2) ∙ ℤ·≡· (pos 2) (fst h x)
           ∙ sym (homPresℤ· h x (pos 2)) ∙ cong (fst h)
             (cong (x ·_) (GroupStr.·IdR (snd (π'Gr 5 (S₊∙ 4))) x) ∙ q) ∙ pres1 (snd h))
        cases p (inr q) = n+z≡z→n≡0 (fst h x) (fst h x)
          (sym (pres· (snd h) x x) ∙ cong (fst h) (q ∙ sym p))

      module Cyclic {A G : Group₀} (h : GroupHom A G)
        (b : GroupHom ℤGroup A) (onto : isSurjective b)
        (e : fst A) (infinite : (z : ℤ) →
          z ℤ[ G ]· (fst h e) ≡ GroupStr.1g (snd G) → z ≡ pos 0) where
        private
          m = compGroupHom b h
          commute : (k l : ℤ) → k ℤ[ G ]· fst m l ≡ l ℤ[ G ]· fst m k
          commute k l = sym (homPresℤ· m l k)
            ∙ cong (fst m) (sym (ℤ·≡· k l) ∙ ·Comm k l ∙ ℤ·≡· l k)
            ∙ homPresℤ· m k l

        injective : isInjective h
        injective x null = PT.rec2 (GroupStr.is-set (snd A) _ _)
          (λ { (k , p) (l , q) → sym p ∙ cong (fst b)
             (infinite k (cong (k ℤ[ G ]·_) (cong (fst h) (sym q))
              ∙ commute k l ∙ cong (l ℤ[ G ]·_) (cong (fst h) p ∙ null)
              ∙ rUnitℤ· G l)) ∙ pres1 (snd b) }) (onto x) (onto e)

      R = π'Gr 4 J.Q.fib
      G = π'Gr 4 J.stage
      K = C.LES.fib
      axis = C.LES.fib→A 4
      forget = J.Q.fib→A 4
      coordinate = compGroupHom (B.L.A→B 4) (GroupEquiv→GroupHom Cal.degree)

      infinite-order : (v : fst R) → fst coordinate v ≡ pos 3 →
        (z : ℤ) → z ℤ[ G ]· fst forget v ≡ 1π' 5 → z ≡ pos 0
      infinite-order v degree z null = ·suc→0 z 2
        (ℤ·≡· z (pos 3) ∙ cong (z ℤ[ ℤGroup ]·_) (sym degree)
          ∙ sym (homPresℤ· coordinate v z) ∙ PT.rec (isSetℤ _ _)
            (λ { (x , p) → cong (fst coordinate) (sym p)
              ∙ torsion (compGroupHom (J.Q.B→fib 4) coordinate) x })
            (J.Q.Ker-fib→A⊂Im-B→fib 4 _ (homPresℤ· forget v z ∙ null)))

      P = C.cover (ptSn 5) ≡ pt K
      p-exists : PT.∥ P ∥₁
      p-exists = Tr.rec PT.squash₁ PT.∣_∣₁ (fst (isConnectedPath 1
        (isConnectedSubtr 2 4 C.fibre-connected) _ _))

      b : P → GroupHom ℤGroup (π'Gr 4 K)
      b p = compGroupHom (GroupEquiv→GroupHom (degree-basis 4)) (π'∘∙Hom 4 (C.cover , p))

      onto : (p : P) → isSurjective (b p)
      onto p a = PT.map (λ { (x , q) → invEq (fst (degree-basis 4)) x ,
        cong (fst (π'∘∙Hom 4 (C.cover , p))) (secEq (fst (degree-basis 4)) x) ∙ q })
        (post-surjective 4 (C.cover , p) C.cover-connected a)

      erase : (x : fst R) →
        fst (C.LES.A→B 4) (fst forget x) ≡ fst (π'∘∙Hom 4 F.to-three) x
      erase = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ST.∣_∣₂ (sym (∘∙-assoc Fin.include (fst , refl) f)
          ∙ cong (_∘∙ f) (ΣPathP (refl , sym (rUnit refl))))

      inj : isInjective axis
      inj x null = PT.rec2 (ST.squash₂ _ _) (λ { p (v , zero , degree) →
        PT.rec (ST.squash₂ _ _) (λ { (e , q) →
          Cyclic.injective axis (b p) (onto p) e
            (λ z eq → infinite-order v degree z (cong (z ℤ[ G ]·_) (sym q) ∙ eq)) x null })
          (C.LES.Ker-A→B⊂Im-fib→A 4 _ (erase v ∙ zero)) }) p-exists relative-three

    include-onto : isSurjective (C.LES.A→B 5)
    include-onto x = C.LES.Ker-B→fib⊂Im-A→B 4 x (inj _
      (C.LES.Im-B→fib⊂Ker-fib→A 4 _ PT.∣ x , refl ∣₁))

    read-onto : isSurjective (π'∘∙Hom 5 J.read-word)
    read-onto x = PT.rec PT.squash₁ (λ { (z , p) → PT.map
      (λ { (u , q) → u , sym (agreement u) ∙ cong (fst (π'∘∙Hom 5 F.read-three)) q ∙ p })
      (include-onto z) })
      (post-surjective 5 F.read-three (isConnectedFunSubtr 7 1 _ F.read-three-connected) x)
      where
      agreement : (u : π' 6 J.stage) → fst (π'∘∙Hom 5 F.read-three) (fst (C.LES.A→B 5) u)
        ≡ fst (π'∘∙Hom 5 J.read-word) u
      agreement = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
        (sym (∘∙-assoc F.read-three Fin.include f) ∙ cong (_∘∙ f) Fin.read-agrees)

-- Reduce surjectivity of η₆* : π₆ S³ → π₇ S³ to the relative part
-- of the second James stage.  All arguments here are at the given
-- unstable dimensions.
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣIso)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import SuspendedEtaChain using (η₃; η₄; η₅)
open import MetastableEtaClassification using (six-four; η₄η₅)
import StemSeven.EtaPre as Pre
open JamesTwoLift using (read-onto)
open import StemSeven.JamesEtaLift using (eta-lift)

open import StemSeven.JamesThirdStem using (EtaOnto)
open import StemSeven.JamesCorrection using (precompose)

L = Ω (S₊∙ 3)
module Pre₅ = Pre.With η₄
byEta = Pre₅.At.by L
realize = π'∘∙Hom 5 J.realize

FibreEta : Type₀
FibreEta = (v : π' 6 J.Q.fib) → isInIm byEta (fst realize v)

private
  open IsGroupHom
  project = J.Q.A→B 5
  incl = J.Q.fib→A 5
  pre = Pre₅.At.by J.stage
  read = π'∘∙Hom 5 J.read-word
  module A = GroupStr (snd (π'Gr 5 J.stage))
  module B = GroupStr (snd (π'Gr 5 (S₊∙ 4)))
  module C = GroupStr (snd (π'Gr 5 L))
  module D = GroupStr (snd (π'Gr 4 L))

  -- In π₆(S⁴) both possible classes lift along η₅ from π₅(J₂).
  match : (b : π' 6 (S₊∙ 4)) →
    PT.∥ Σ[ u ∈ π' 5 J.stage ] fst project (fst pre u) ≡ b ∥₁
  match = ST.elim (λ _ → isProp→isSet PT.squash₁) λ f → PT.rec PT.squash₁
    (λ { (inl p) → PT.∣ 1π' 5 , cong (fst project) (pres1 (snd pre))
         ∙ pres1 (snd project) ∙ cong ST.∣_∣₂ (sym p) ∣₁
       ; (inr p) → PT.map (λ { (u , q) → u , Pre₅.commute J.collapse u
           ∙ cong (fst (Pre₅.At.by (S₊∙ 4))) q ∙ cong ST.∣_∣₂ (sym p) }) eta-lift })
    (six-four f)

  compare : (v : π' 6 J.Q.fib) → fst realize v ≡ fst read (fst incl v)
  compare = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
    cong ST.∣_∣₂ (∘∙-assoc J.read-word (fst , refl) f)

  module Algebra {X Y Z T : Group₀}
    (φ : GroupHom X Y) (h : GroupHom X Z) (g : GroupHom T Z)
    (ker : (v : fst X) → isInKer φ v → isInIm g (fst h v)) where
    module U = GroupStr (snd X)
    module V = GroupStr (snd Y)
    module W = GroupStr (snd Z)
    module M = GroupStr (snd T)

    solve : (x a : fst X) (b : fst T) → fst φ a ≡ fst φ x → fst h a ≡ fst g b →
      isInIm g (fst h x)
    solve x a b eq over = PT.map (λ { (t , q) → t M.· b , pres· (snd g) t b
      ∙ cong₂ W._·_ q (sym over) ∙ sym (pres· (snd h) d a)
      ∙ cong (fst h) cancel }) (ker d zero)
      where
      d = x U.· U.inv a
      zero : isInKer φ d
      zero = pres· (snd φ) x (U.inv a) ∙ cong (fst φ x V.·_)
        (presinv (snd φ) a ∙ cong V.inv eq) ∙ V.·InvR _
      cancel : d U.· a ≡ x
      cancel = sym (U.·Assoc x (U.inv a) a) ∙ cong (x U.·_) (U.·InvL a) ∙ U.·IdR x

  via : FibreEta → (v : π' 6 J.stage) → isInKer project v → isInIm byEta (fst read v)
  via small v null = PT.rec PT.squash₁ (λ { (u , p) → PT.map
    (λ { (t , q) → t , q ∙ compare u ∙ cong (fst read) p }) (small u) })
    (J.Q.Ker-A→B⊂Im-fib→A 5 v null)

  stage : FibreEta → (x : π' 6 J.stage) → isInIm byEta (fst read x)
  stage small x = PT.rec PT.squash₁ (λ { (u , eq) →
    Algebra.solve project read byEta (via small) x (fst pre u)
      (fst (π'∘∙Hom 4 J.read-word) u) eq (Pre₅.commute J.read-word u) })
      (match (fst project x))

  adj₅ = ST.setTruncIso (botᵣIso {A = S₊∙ 2} 5)
  adj₆ = ST.setTruncIso (botᵣIso {A = S₊∙ 2} 6)

  transpose : (x : π' 5 L) →
    precompose (Iso.fun adj₅ x) ≡ Iso.fun adj₆ (fst byEta x)
  transpose = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
    (cong (Iso.fun (botᵣIso {A = S₊∙ 2} 5) f ∘∙_) (sym (Pre.With.to-normal η₅))
      ∙ ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl })
        , sym (rUnit refl)))

from-fibre : FibreEta → EtaOnto
from-fibre small y = PT.rec PT.squash₁ (λ { (x , p) → PT.map
  (λ { (u , q) → Iso.fun adj₅ u , transpose u ∙ cong (Iso.fun adj₆) (q ∙ p)
     ∙ Iso.sec adj₆ y }) (stage small x) }) (read-onto (Iso.inv adj₆ y))

to-fibre : EtaOnto → FibreEta
to-fibre onto v = PT.map (λ { (x , p) → Iso.inv adj₅ x ,
  sym (Iso.ret adj₆ _) ∙ cong (Iso.inv adj₆)
    (sym (transpose (Iso.inv adj₅ x)) ∙ cong precompose (Iso.sec adj₅ x) ∙ p)
    ∙ Iso.ret adj₆ _ }) (onto (Iso.fun adj₆ (fst realize v)))
